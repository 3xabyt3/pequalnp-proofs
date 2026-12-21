#!/usr/bin/env python3
"""slotlp: shared AG25 slot / cover LP library (BUILD_IDEAS #18).  Run with python3 -I.

Slot LP (the model behind ~60 worker lp*.py scripts): fixed blocks (a, b = box(B), ...) + K slots; slot k < #pins
holds a block through pin s_k (optionally with a class: row count / area); the other slots are free.  Columns =
(group, maximal block) pairs: one group per constrained slot (sum = 1) + one free group.  Rows: cover every residual
zero >= 1, every row point / column >= degree (minus fixed blocks), block-count rows (#area>=m in [lo,hi], #6x9 ...),
optional far-pair rows.  Objective: min free weight (or total weight); the piece is refuted iff LP > threshold
(= number of free slots).  Solved by column generation (scipy HiGHS); branches = bound changes on one group,
warm-started from the root column pool; with a threshold, branches stop early (master <= thr: FAILS; Lagrangian
bound > thr: REFUTED).

Cover LP (closure family, statements with `let D` / `closed b`): max sum y over D, every closed box loads <= 1.

CLI:  slotlp.py root   <stmt|spec.json> [--relax]
      slotlp.py table  <stmt|spec.json> --branch-on SLOT [--limit N] [--exact] [--out TSV]
      slotlp.py refute <stmt|spec.json> --branch-on SLOT [--k K] [--out TSV]
      slotlp.py cover  <stmt>
      slotlp.py spec   <stmt>            (print the parsed spec as JSON; edit it and pass the .json instead)
LP values are floats: a screen / steering tool, not a certificate.
"""
import sys, os, re, time, json, pickle, hashlib, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import ag25 as g  # noqa: E402

OG = os.environ.get('PNP_WORK', os.path.abspath('pnp_work'))
CACHE = os.path.join(OG, 'work', 'kb', 'slotlp_cache')
STMTS = os.path.join(OG, 'work', 'kb', '_stmts')
pc = g.pc
BIG = 1000.0


class NotThisShape(Exception):
    pass


# ---------------------------------------------------------------- block pool (vectorised incidence)
class Pool:
    _inst = None

    @classmethod
    def get(cls):
        if cls._inst is None:
            cls._inst = cls()
        return cls._inst

    def __init__(self):
        bl = g.blocks()
        self.blocks = bl
        self.n = len(bl)
        self.rm = np.array([b[0] for b in bl], np.int64)
        self.cm = np.array([b[1] for b in bl], np.int64)
        self.RB = ((self.rm[:, None] >> np.arange(25)) & 1).astype(bool)   # n x 25
        self.CB = ((self.cm[:, None] >> np.arange(30)) & 1).astype(bool)   # n x 30
        self.nr = self.RB.sum(1)
        self.nc = self.CB.sum(1)
        self.area = self.nr * self.nc
        self.Z = sorted(g.ZEROS)
        zmap = -np.ones(750, np.int64)
        zmap[self.Z] = np.arange(len(self.Z))
        rows, cols = [], []
        for s in range(0, self.n, 40000):
            X = (self.RB[s:s + 40000, :, None] & self.CB[s:s + 40000, None, :]).reshape(-1, 750)
            r, c = np.nonzero(X)
            rows.append(zmap[c]); cols.append(r + s)
        rows = np.concatenate(rows); cols = np.concatenate(cols)
        assert (rows >= 0).all()
        self.Cell = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(self.Z), self.n))
        self.Row = sp.csr_matrix(self.RB.T.astype(float))
        self.Col = sp.csr_matrix(self.CB.T.astype(float))
        self.index = {b: k for k, b in enumerate(bl)}

    def has(self, cell):
        i, j = cell
        return self.RB[:, i] & self.CB[:, j]


def rmask(L):
    return sum(1 << i for i in L)


def bits(x, n=30):
    return [i for i in range(n) if x >> i & 1]


# ---------------------------------------------------------------- spec -> model
"""Spec (JSON-able dict):
  fixed: [[rowmask, colmask], ...]     blocks always present (a, b = box(B), forced blocks)
  pins: [[i, j], ...]                  slot k contains cell pins[k]
  slots: K                             total number of slots (default 12)
  classes: {k: {rows_lo, rows_hi, rowmask, area_lo, area_hi}}   per-slot class (slot may be > #pins)
  excl_rows: [rowmask...]  excl_cols: [colmask...]   F / G exclusions (every slot)
  area_max: n (every slot area <= n)   avoid_row: r (blocks must not contain row r)
  counts: [{area_ge: m, lo:, hi:} | {shape: [6, 9], lo:, hi:}]   counts over the K slots
  degree: d                            every row point / column in >= d blocks of fixed + slots
  far: [[j, k, need], ...]             #slot blocks containing column j but not k >= need
  noeq: [k...]                         constrained slots whose '= 1' row is dropped
  objective: 'free' | 'total'          threshold: refute iff LP > threshold (default K - #groups)
"""


def norm_spec(spec):
    s = dict(spec)
    s.setdefault('fixed', []); s.setdefault('pins', []); s.setdefault('slots', 12)
    s['classes'] = {int(k): v for k, v in s.get('classes', {}).items()}
    for k in ('excl_rows', 'excl_cols', 'counts', 'far', 'noeq', 'relaxed'):
        s.setdefault(k, [])
    s.setdefault('degree', 3); s.setdefault('objective', 'free')
    s.setdefault('area_max', None); s.setdefault('avoid_row', None)
    return s


def spec_key(spec):
    d = {k: v for k, v in spec.items() if k not in ('name', 'relaxed', 'stmt')}
    d['classes'] = {str(k): v for k, v in sorted(d['classes'].items())}
    return hashlib.sha1(json.dumps(d, sort_keys=True).encode()).hexdigest()[:12]


class Model:
    def __init__(self, spec):
        P = self.P = Pool.get()
        s = self.spec = norm_spec(spec)
        t0 = time.time()
        ok = np.ones(P.n, bool)
        if s['excl_rows']:
            ok &= ~np.isin(P.rm, np.array(s['excl_rows'], np.int64))
        if s['excl_cols']:
            ok &= ~np.isin(P.cm, np.array(s['excl_cols'], np.int64))
        if s['area_max'] is not None:
            ok &= P.area <= s['area_max']
        if s['avoid_row'] is not None:
            ok &= ~P.RB[:, s['avoid_row']]
        self.ok = ok
        gslots = sorted(set(range(len(s['pins']))) | set(s['classes']))
        groups = []
        for k in gslots:
            m = ok.copy()
            if k < len(s['pins']):
                m &= P.has(tuple(s['pins'][k]))
            c = s['classes'].get(k, {})
            if 'rows_lo' in c: m &= P.nr >= c['rows_lo']
            if 'rows_hi' in c: m &= P.nr <= c['rows_hi']
            if 'rowmask' in c: m &= P.rm == c['rowmask']
            if 'area_lo' in c: m &= P.area >= c['area_lo']
            if 'area_hi' in c: m &= P.area <= c['area_hi']
            groups.append(np.flatnonzero(m))
        groups.append(np.flatnonzero(ok))
        self.gslots = gslots
        self.groups = groups
        self.ng = len(groups)
        self.off = np.cumsum([0] + [len(x) for x in groups])
        self.nv = int(self.off[-1])
        vb = np.concatenate(groups)
        self.vb = vb
        self.vg = np.repeat(np.arange(self.ng), [len(x) for x in groups])
        # rows
        fixed = [tuple(f) for f in s['fixed']]
        cov = set()
        for f in fixed:
            cov |= g.cells(f)
        keep = [t for t, c in enumerate(P.Z) if c not in cov]
        d = s['degree']
        rowneed = [max(0, d - sum(f[0] >> p & 1 for f in fixed)) for p in range(25)]
        colneed = [max(0, d - sum(f[1] >> j & 1 for f in fixed)) for j in range(30)]
        blocks_rows = [-P.Cell[keep][:, vb], -P.Row[:, vb], -P.Col[:, vb]]
        b = [-1.0] * len(keep) + [-x for x in rowneed] + [-x for x in colneed]
        names = ['cover'] * len(keep) + ['row%d' % p for p in range(25)] + ['col%d' % j for j in range(30)]
        for c in s['counts']:
            if 'area_ge' in c:
                ind = (P.area[vb] >= c['area_ge']).astype(float); nm = 'N%d' % c['area_ge']
            else:
                r_, c_ = c['shape']; ind = ((P.nr[vb] == r_) & (P.nc[vb] == c_)).astype(float); nm = 'N%dx%d' % (r_, c_)
            row = sp.csr_matrix(ind.reshape(1, -1))
            if c.get('lo') is not None:
                blocks_rows.append(-row); b.append(-float(c['lo'])); names.append(nm + '>=')
            if c.get('hi') is not None:
                blocks_rows.append(row); b.append(float(c['hi'])); names.append(nm + '<=')
        for j, k, need in s['far']:
            ind = (P.CB[vb, j] & ~P.CB[vb, k]).astype(float)
            blocks_rows.append(-sp.csr_matrix(ind.reshape(1, -1))); b.append(-float(need)); names.append('far%d,%d' % (j, k))
        self.Aub = sp.vstack(blocks_rows).tocsc()
        self.bub = np.array(b, float)
        self.rownames = names
        eqg = [gi for gi, k in enumerate(gslots) if k not in s['noeq']]
        self.eqg = eqg
        E = sp.lil_matrix((len(eqg), self.nv))
        for r_, gi in enumerate(eqg):
            E[r_, self.off[gi]:self.off[gi + 1]] = 1
        self.Aeq = E.tocsc()
        self.beq = np.ones(len(eqg))
        self.c = np.zeros(self.nv)
        if s['objective'] == 'free':
            self.c[self.off[-2]:] = 1.0
        else:
            self.c[:] = 1.0
        nfree = s['slots'] - len(gslots)
        self.threshold = s.get('threshold', nfree if s['objective'] == 'free' else s['slots'])
        self.AubT = self.Aub.T.tocsr(); self.AeqT = self.Aeq.T.tocsr()
        self.root = None
        self.build_s = round(time.time() - t0, 1)

    # -- column generation on an allowed column set
    def colgen(self, allowed=None, init=None, threshold=None, method='highs-ipm', add=500, tol=1e-9, maxit=200, log=None):
        nv, mu, me = self.nv, self.Aub.shape[0], self.Aeq.shape[0]
        if allowed is None:
            allowed = np.ones(nv, bool)
        act = np.zeros(nv, bool)
        if init is None:
            act[np.random.default_rng(1).choice(nv, min(3000, nv), replace=False)] = True
        else:
            act[init] = True
        act &= allowed
        # every non-empty allowed group needs at least one active column
        for gi in range(self.ng):
            a = allowed[self.off[gi]:self.off[gi + 1]]
            if a.any() and not act[self.off[gi]:self.off[gi + 1]].any():
                act[self.off[gi] + np.flatnonzero(a)[:50]] = True
        Sub = -sp.identity(mu, format='csc')
        Z2 = sp.csc_matrix((mu, 2 * me)); Ie = sp.identity(me, format='csc'); Ze = sp.csc_matrix((me, mu))
        lps = []
        t0 = time.time()
        for it in range(maxit):
            idx = np.flatnonzero(act)
            A1 = sp.hstack([self.Aub[:, idx], Sub, Z2], format='csc')
            E1 = sp.hstack([self.Aeq[:, idx], Ze, Ie, -Ie], format='csc')
            cc = np.concatenate([self.c[idx], np.full(mu + 2 * me, BIG)])
            t = time.time()
            if me:
                r = linprog(cc, A_ub=A1, b_ub=self.bub, A_eq=E1, b_eq=self.beq, bounds=(0, None), method=method)
            else:
                r = linprog(cc, A_ub=A1, b_ub=self.bub, bounds=(0, None), method=method)
            lps.append(round(time.time() - t, 1))
            if r.status != 0:
                raise RuntimeError('LP status %s: %s' % (r.status, r.message))
            lam = r.ineqlin.marginals
            mu_ = r.eqlin.marginals if me else np.zeros(0)
            red = self.c - self.AubT @ lam - (self.AeqT @ mu_ if me else 0)
            red_all = red
            red = red.copy(); red[~allowed] = np.inf
            art = float(r.x[len(idx):].sum())
            z = float(r.fun)
            lb = self.lagrange_bound(z, red, threshold)
            res = dict(value=z, art=art, iters=it + 1, cols=len(idx), lps=lps, lb=lb)
            if log:
                log('it %d cols %d obj %.6f art %.3g lb %s minrc %.4g' % (it, len(idx), z, art, lb, red.min()))
            red_new = red.copy(); red_new[act] = np.inf
            neg = np.flatnonzero(red_new < -tol)
            if threshold is not None:
                if art <= 1e-9 and z <= threshold - 1e-9:
                    res.update(status='FAILS', exact=len(neg) == 0)
                    break
                if lb is not None and lb > threshold + 1e-7:
                    res.update(status='REFUTED', exact=len(neg) == 0)
                    break
            if len(neg) == 0:
                st = 'OPT'
                if threshold is not None:
                    st = 'REFUTED' if (art > 1e-9 or z > threshold + 1e-7) else 'FAILS'
                res.update(status=st, exact=True, value=z if art <= 1e-9 else float('inf'))
                break
            act[neg[np.argsort(red_new[neg])[:max(add, len(idx) // 4) if init is None else add]]] = True
        else:
            res.update(status='MAXIT', exact=False)
        res['pool'] = idx
        res['support'] = idx[r.x[:len(idx)] > 1e-12]
        res['red'] = red_all
        res['secs'] = round(time.time() - t0, 1)
        return res

    def lagrange_bound(self, z, red, threshold):
        """c.x >= z + red.x for every feasible x; sum x = 1 on '=1' groups, sum of cost-1 non-eq columns <= threshold."""
        if threshold is None:
            return None
        lb = z
        eqset = set(self.eqg)
        for gi in range(self.ng):
            seg = red[self.off[gi]:self.off[gi + 1]]
            m = seg.min() if len(seg) else 0.0
            if not np.isfinite(m) or m >= 0:
                continue
            if gi in eqset:
                lb += m
            elif np.all(self.c[self.off[gi]:self.off[gi + 1]] == 1.0):
                lb += threshold * m
            else:
                return None
        return round(float(lb), 9)

    # -- root (cached per mask/spec)
    def solve(self, log=None, use_cache=True):
        key = spec_key(self.spec)
        fn = os.path.join(CACHE, '%s.pkl' % self.spec.get('mask', 'nomask'))
        store = {}
        if use_cache and os.path.exists(fn):
            store = pickle.load(open(fn, 'rb'))
            if key in store and store[key]['nv'] == self.nv:
                ent = store[key]
                init = ent['pool']
                res = self.colgen(init=init, log=log)
                self.root = res
                return res
        res = self.colgen(log=log, add=2000)
        self.root = res
        if use_cache:
            os.makedirs(CACHE, exist_ok=True)
            store = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else {}
            store[key] = dict(spec=self.spec, nv=self.nv, groups=[len(x) for x in self.groups], ok_bits=np.packbits(self.ok),
                              value=res['value'], pool=res['pool'].astype(np.int32), support=res['support'].astype(np.int32),
                              when=time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime()))
            tmp = fn + '.tmp%d' % os.getpid()
            pickle.dump(store, open(tmp, 'wb')); os.replace(tmp, fn)
        return res

    # -- branching
    def slot_group(self, slot):
        if slot not in self.gslots:
            raise ValueError('slot %d has no group (constrained slots: %s)' % (slot, self.gslots))
        return self.gslots.index(slot)

    def branch_options(self, slot):
        gi = self.slot_group(slot)
        return [int(b) for b in self.groups[gi]]

    def branch(self, fix, threshold=None, log=None, **kw):
        """fix: {slot: [pool block ids]} -> group restricted to those blocks (bound change); warm from root pool."""
        if self.root is None:
            self.solve()
        allowed = np.ones(self.nv, bool)
        extra = []
        for slot, bl in fix.items():
            gi = self.slot_group(slot)
            seg = slice(self.off[gi], self.off[gi + 1])
            keep = np.isin(self.groups[gi], np.array(bl, np.int64))
            allowed[seg] = keep
            extra.extend((self.off[gi] + np.flatnonzero(keep)).tolist())
        init = np.union1d(self.root['pool'], np.array(extra, np.int64))
        return self.colgen(allowed=allowed, init=init, threshold=threshold, log=log, **kw)

    def describe(self, bid):
        b = self.P.blocks[bid]
        return 'rows%s cols%d area%d' % (bits(b[0], 25), pc(b[1]), pc(b[0]) * pc(b[1]))


# ---------------------------------------------------------------- statement parser (slot family)
def _defs(text):
    """let-name -> definition text (multi-line lets joined)."""
    out, cur = {}, None
    for line in text.split('\n'):
        m = re.match(r'let (\w+)((?:\s*\([^)]*\))*)\s*(?::[^=]*)?:=\s*(.*)', line)
        if m:
            cur = m.group(1); out[cur] = m.group(3)
        elif line.startswith('  ') and cur:
            out[cur] += '\n' + line
        else:
            cur = None
    return out


def _fin(s):
    return [int(x) for x in re.findall(r'\d+', s)]


def _split_conj(s):
    """split a conjunction at top-level ' ∧ ' (parentheses aware)."""
    parts, depth, cur, i = [], 0, '', 0
    while i < len(s):
        ch = s[i]
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        if depth == 0 and s.startswith(' ∧ ', i):
            parts.append(cur.strip()); cur = ''; i += 3; continue
        cur += ch; i += 1
    if cur.strip():
        parts.append(cur.strip())
    return parts


def _strip_paren(t):
    t = t.strip()
    while t.startswith('(') and t.endswith(')'):
        d = 0
        for k, ch in enumerate(t):
            d += ch == '('; d -= ch == ')'
            if d == 0 and k < len(t) - 1:
                return t
        t = t[1:-1].strip()
    return t


N_AREA = r'fun \(R : Fin \d+ → Finset \(Fin 25\)\) \(n : ℕ\) => \(List\.ofFn R\)\.countP \(fun r => decide \(n ≤ r\.card \* \(box r\)\.2\.card\)\)'
N_SHAPE = r'fun \(R : Fin \d+ → Finset \(Fin 25\)\) => \(List\.ofFn R\)\.countP \(fun r => decide \(r\.card = (\d+) ∧ \(box r\)\.2\.card = (\d+)\)\)'
LARGE = r'fun \(R : Fin \d+ → Finset \(Fin 25\)\) \(n : ℕ\) => ∃ t, n ≤ \(R t\)\.card \* \(box \(R t\)\)\.2\.card'
FG = r'∀ t, R t ∉ F ∧ \(box \(R t\)\)\.2 ∉ G'
COUNT49 = r'(\d+) ≤ \(List\.ofFn \(fun t => box \(R t\)\)\)\.countP \(fun r => decide \((\d+) ≤ r\.1\.card \* r\.2\.card\)\)'


def spec_from_statement(path, relax=False):
    text = open(path).read()
    D = _defs(text)
    s = norm_spec({})
    s['stmt'] = os.path.basename(path)
    s['name'] = os.path.basename(path).replace('.txt', '')
    if 'P' not in D or 'fun (B' not in D['P']:
        raise NotThisShape('no slot predicate P B R (cover-family statements: use the cover command)')
    if _fin(D['M']) != list(g.M):
        raise NotThisShape('table M differs from ag25.M')
    am = re.match(r'\(\{([\d,]*)\}, \{([\d,]*)\}\)', D['a'].strip())
    a = (rmask(_fin(am.group(1))), rmask(_fin(am.group(2))))
    pins = [tuple(map(int, p)) for p in re.findall(r'\((\d+),(\d+)\)', D['s'])]
    Ptxt = D['P']
    K = int(re.search(r'\(R : Fin (\d+) →', Ptxt).group(1))
    s['slots'] = K
    mm = re.search(r'\(∑ i ∈ B, 2\^i\.val : ℕ\) = (\d+)', Ptxt)
    if not mm:
        raise NotThisShape('mask B not fixed in P')
    mask = int(mm.group(1)); B = mask
    b = g.box(B)
    s['mask'] = mask
    # checks on b
    notes = []
    if 'B.card = 4' in Ptxt and pc(B) != 4: notes.append('B.card != 4')
    m2 = re.search(r'\(B ∩ a\.1\)\.card = (\d+)', Ptxt)
    if m2 and pc(B & a[0]) != int(m2.group(1)): notes.append('(B ∩ a.1).card mismatch')
    m3 = re.search(r'(\d+) ≤ b\.2\.card', Ptxt)
    if m3 and pc(b[1]) < int(m3.group(1)): notes.append('b.2.card too small')
    if 'avoid b' in Ptxt and any(b[0] >> i & 1 and b[1] >> j & 1 for i, j in pins): notes.append('b hits a pin')
    if notes:
        s['vacuous'] = notes
    if not re.search(r'L := a :: b :: List\.ofFn', Ptxt):
        raise NotThisShape('L is not a :: b :: slots')
    s['fixed'] = [list(a), list(b)]
    if '(s k).1 ∈ r.1 ∧ (s k).2 ∈ r.2' in Ptxt:
        s['pins'] = [list(p) for p in pins]
    md = re.search(r'∀ i : Fin 25, (\d+) ≤ L\.countP \(fun r => i ∈ r\.1\)', Ptxt)
    s['degree'] = int(md.group(1)) if md else 0
    if 'z i j → ∃ r ∈ L' not in Ptxt:
        raise NotThisShape('P has no cover conjunct')
    F = [rmask(_fin(x)) if x != 'a.1' else a[0] for x in re.findall(r'\{[\d,]*\}|a\.1', D.get('F', ''))] if 'F' in D else []
    G = [rmask(_fin(x)) for x in re.findall(r'\{[\d,]*\}', D.get('G', ''))] if 'G' in D else []
    if '\n¬ ∃ B R,' not in text:
        raise NotThisShape('final line is not "¬ ∃ B R, <conjunction>"')
    last = text[text.index('\n¬ ∃ B R,') + len('\n¬ ∃ B R,'):].strip()
    last = re.sub(r'\s+', ' ', last)
    relaxed = []
    Ndef = D.get('N', '')
    n_area = bool(re.fullmatch(N_AREA, Ndef.strip()))
    n_shape = re.fullmatch(N_SHAPE, Ndef.strip())
    def count(kind, lo=None, hi=None):
        c = dict(kind); c['lo'] = lo; c['hi'] = hi; s['counts'].append(c)
    def term(t, neg=False):
        t = _strip_paren(t)
        if t.startswith('¬ '):
            return term(t[2:], not neg)
        if t == 'P B R' and not neg:
            return True
        m = re.fullmatch(r'\(R (\d+)\)\.card (=|≤) (\d+)', t) or re.fullmatch(r'(\d+) (≤) \(R (\d+)\)\.card', t)
        if m and not neg:
            if t.startswith('(R'):
                k, op, n = int(m.group(1)), m.group(2), int(m.group(3))
                c = s['classes'].setdefault(k, {})
                if op == '=': c['rows_lo'] = c['rows_hi'] = n
                else: c['rows_hi'] = n
            else:
                n, k = int(m.group(1)), int(m.group(3))
                s['classes'].setdefault(k, {})['rows_lo'] = n
            return True
        m = re.fullmatch(r'(\d+) ≤ \(R (\d+)\)\.card \* \(box \(R \2\)\)\.2\.card', t)
        if m:
            k, n = int(m.group(2)), int(m.group(1))
            c = s['classes'].setdefault(k, {})
            if neg: c['area_hi'] = n - 1
            else: c['area_lo'] = n
            return True
        m = re.fullmatch(r'large R (\d+)', t)
        if m and re.fullmatch(LARGE, D.get('large', '').strip()):
            n = int(m.group(1))
            if neg: s['area_max'] = min(s['area_max'] or 10**9, n - 1)
            else: count({'area_ge': n}, lo=1)
            return True
        m = re.fullmatch(r'(\d+) ≤ N R (\d+)', t) or re.fullmatch(r'N R (\d+) ≤ (\d+)', t)
        if m and n_area:
            if t.startswith('N'):
                n, v = int(m.group(1)), int(m.group(2))
                if neg: count({'area_ge': n}, lo=v + 1)
                else: count({'area_ge': n}, hi=v)
            else:
                v, n = int(m.group(1)), int(m.group(2))
                if neg: count({'area_ge': n}, hi=v - 1)
                else: count({'area_ge': n}, lo=v)
            return True
        m = re.fullmatch(r'(\d+) ≤ N R', t) or re.fullmatch(r'N R (=|≤) (\d+)', t)
        if m and n_shape:
            sh = [int(n_shape.group(1)), int(n_shape.group(2))]
            if t.startswith('N'):
                v = int(m.group(2))
                if neg and m.group(1) == '≤': count({'shape': sh}, lo=v + 1)
                elif neg: return False
                elif m.group(1) == '=': count({'shape': sh}, lo=v, hi=v)
                else: count({'shape': sh}, hi=v)
            else:
                v = int(m.group(1))
                if neg: count({'shape': sh}, hi=v - 1)
                else: count({'shape': sh}, lo=v)
            return True
        m = re.fullmatch(r'B = \{([\d,]*)\}', t)
        if m and not neg:
            if rmask(_fin(m.group(1))) != mask:
                s['vacuous'] = s.get('vacuous', []) + ['B = {%s} differs from mask' % m.group(1)]
            return True
        m = re.fullmatch(r'\((\d+) : Fin 25\) ∈ B', t)
        if m:
            if bool(mask >> int(m.group(1)) & 1) == neg:
                s['vacuous'] = s.get('vacuous', []) + [t + ' false for mask']
            return True
        m = re.fullmatch(r'(?:(\d+) ≤ )?\(List\.ofFn R\)\.countP \(fun r => decide \((\d+) ≤ r\.card \* \(box r\)\.2\.card\)\)(?: (=|≤) (\d+))?', t)
        if m and (m.group(1) is None) != (m.group(3) is None):
            n = int(m.group(2))
            if m.group(1) is not None:
                v = int(m.group(1))
                if neg: count({'area_ge': n}, hi=v - 1)
                else: count({'area_ge': n}, lo=v)
            elif m.group(3) == '=' and not neg:
                v = int(m.group(4)); count({'area_ge': n}, lo=v, hi=v)
            elif m.group(3) == '≤':
                v = int(m.group(4))
                if neg: count({'area_ge': n}, lo=v + 1)
                else: count({'area_ge': n}, hi=v)
            else:
                return False
            return True
        if t == 'live R' and not neg and 'live' in D:
            body = re.sub(r'\s+', ' ', D['live'].split('=>', 1)[1].strip())
            ok = True
            fg = 'R t ∉ F ∧ (box (R t)).2 ∉ G'
            if body.endswith('∀ t, ' + fg):
                s['excl_rows'] = F; s['excl_cols'] = G
                body = body[:-len('∀ t, ' + fg)].rstrip()
                body = body[:-1].rstrip() if body.endswith('∧') else body
            for u in _split_conj(body) if body else []:
                u = _strip_paren(u)
                if re.fullmatch(COUNT49, u):
                    mm_ = re.fullmatch(COUNT49, u); count({'area_ge': int(mm_.group(2))}, lo=int(mm_.group(1)))
                elif u == 'Function.Injective R':
                    relaxed.append('live: Function.Injective R (dropped: LP relaxation)')
                elif not term(u):
                    ok = False; relaxed.append('live: ' + u)
            return ok
        return False
    for t in _split_conj(last):
        if not term(t):
            if not relax:
                raise NotThisShape('unparsed conjunct: %s   (use --relax to drop it; dropping keeps the LP a valid relaxation)' % t)
            relaxed.append(t)
    if relaxed:
        unk = [r for r in relaxed if 'Injective' not in r]
        if unk and not relax:
            raise NotThisShape('unparsed: %s' % unk)
    s['relaxed'] = relaxed
    return s


def load_spec(arg, relax=False):
    if arg.endswith('.json'):
        return norm_spec(json.load(open(arg)))
    p = arg if os.path.exists(arg) else os.path.join(STMTS, arg + '.txt')
    return spec_from_statement(p, relax)


# ---------------------------------------------------------------- cover LP (closure family)
def cover_lp(path, log=print, method='highs-ipm'):
    text = open(path).read()
    D = _defs(text)
    if 'D' not in D or 'closed' not in D:
        raise NotThisShape('not a cover statement (needs let D and let closed)')
    if _fin(D['M']) != list(g.M):
        raise NotThisShape('table M differs')
    Dm = _fin(D['D'])
    m = re.search(r'b &&& M\.getD (\d+) 0 ≠ 0', D['closed'])
    if not m:
        raise NotThisShape('closed b without the row-avoid clause')
    r0 = int(m.group(1))
    P = Pool.get()
    cells = [i * 30 + j for i in range(25) for j in range(30) if Dm[i] >> j & 1]
    zset = set(P.Z)
    assert all(c in zset for c in cells), 'D cell not a zero'
    ids = np.flatnonzero(~P.RB[:, r0])
    zi = {c: t for t, c in enumerate(P.Z)}
    A = P.Cell[[zi[c] for c in cells]][:, ids].T.tocsr()   # boxes x D-cells
    t = time.time()
    r = linprog(-np.ones(len(cells)), A_ub=A, b_ub=np.ones(A.shape[0]), bounds=(0, None), method=method)
    val = -r.fun
    log('cover LP %s: D %d cells, closed boxes avoiding row %d: %d, max sum y = %.6f (%.1f s)' % (os.path.basename(path), len(cells), r0, len(ids), val, time.time() - t))
    return val, r.x, ids


# ---------------------------------------------------------------- CLI
def main():
    ap = argparse.ArgumentParser(description='AG25 slot/cover LP library (#18)')
    ap.add_argument('cmd', choices=['root', 'table', 'refute', 'cover', 'spec'])
    ap.add_argument('target', help='statement path / unit id (work/kb/_stmts) / spec .json')
    ap.add_argument('--branch-on', type=int, help='slot to branch on (one branch per block of its group)')
    ap.add_argument('--k', type=int, default=3, help='refute: stop after K failing branches')
    ap.add_argument('--limit', type=int, help='table: only the first N branches')
    ap.add_argument('--only', help='table: comma-separated branch indices')
    ap.add_argument('--exact', action='store_true', help='table: exact LP values (no threshold early stop)')
    ap.add_argument('--relax', action='store_true', help='drop unparsed conjuncts (valid relaxation, printed)')
    ap.add_argument('--no-cache', action='store_true')
    ap.add_argument('--out', help='TSV of every solved branch')
    ap.add_argument('-v', action='store_true')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method (default highs-ipm; highs = old dual simplex)')
    A = ap.parse_args()
    if A.cmd == 'cover':
        p = A.target if os.path.exists(A.target) else os.path.join(STMTS, A.target + '.txt')
        cover_lp(p, method=A.lp_method); return
    spec = load_spec(A.target, A.relax)
    if A.cmd == 'spec':
        print(json.dumps(spec, indent=1)); return
    if spec.get('vacuous'):
        print('NOTE: b-conditions fail (%s): the statement is vacuous for this mask' % spec['vacuous'])
    if spec['relaxed']:
        print('relaxed (dropped):', spec['relaxed'])
    T0 = time.time()
    M = Model(spec)
    log = (lambda m: print('  ' + m, flush=True)) if A.v else None
    print('model %s mask %s: %d slots, groups %s, %d columns, %d rows, threshold %s (build %.1f s)' % (
        spec.get('name', ''), spec.get('mask'), spec['slots'], [len(x) for x in M.groups], M.nv, M.Aub.shape[0] + M.Aeq.shape[0], M.threshold, M.build_s), flush=True)
    root = M.solve(log=log, use_cache=not A.no_cache)
    thr = M.threshold
    print('ROOT LP %.6f art %.3g iters %d pool %d (%.1f s)  -> %s' % (root['value'], root['art'], root['iters'], root['cols'], root['secs'],
          'REFUTED at root (LP > %s)' % thr if root['art'] > 1e-9 or root['value'] > thr + 1e-7 else 'not refuted at root (LP <= %s)' % thr), flush=True)
    if A.cmd == 'root':
        return
    if A.branch_on is None:
        sys.exit('--branch-on SLOT needed')
    opts = M.branch_options(A.branch_on)
    gi = M.slot_group(A.branch_on)
    red = root['red'][M.off[gi]:M.off[gi + 1]]
    order = list(range(len(opts)))
    if A.cmd == 'refute':
        order.sort(key=lambda t: red[t])         # weakest first: smallest root bound z + rc
    if A.only:
        order = [int(x) for x in A.only.split(',')]
    if A.limit:
        order = order[:A.limit]
    out = open(A.out, 'w') if A.out else None
    if out:
        out.write('#slotlp %s %s slot %d threshold %s root %.6f\n#idx\tblock_id\tblock\troot_bound\tstatus\tvalue\tlb\texact\titers\tsecs\n' % (
            A.cmd, spec.get('name', ''), A.branch_on, thr, root['value']))
    fails, n = [], 0
    for t in order:
        bid = opts[t]
        res = M.branch({A.branch_on: [bid]}, threshold=None if (A.cmd == 'table' and A.exact) else thr, log=log)
        n += 1
        st = res['status'] if res['status'] != 'OPT' else ('REFUTED' if res['value'] > thr + 1e-7 else 'FAILS')
        line = '%d\t%d\t%s\t%.4f\t%s\t%.6f\t%s\t%s\t%d\t%.1f' % (t, bid, M.describe(bid), root['value'] + red[t], st, res['value'], res['lb'], res['exact'], res['iters'], res['secs'])
        print(line, flush=True)
        if out:
            out.write(line + '\n'); out.flush()
        if st == 'FAILS':
            fails.append(line)
            if A.cmd == 'refute' and len(fails) >= A.k:
                break
    print('SUMMARY %s: %d/%d branches solved, %d FAILS (LP <= %s), %.0f s total' % (A.cmd, n, len(opts), len(fails), thr, time.time() - T0))
    if fails:
        print('FAILING BRANCHES (record every one in the give-back):')
        for f in fails:
            print('  ' + f)
    if out:
        out.close()


if __name__ == '__main__':
    main()

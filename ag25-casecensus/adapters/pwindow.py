"""pwindow — AG25 weight-table window pieces (dc273ea468a5, f170e0375994, …):
  lets M R W C g a (a = the D/R/q table);  ∀ P:R,0∉P → <hyps on P> → ∃ w:W,(∀i j,0<w i j → 0<a i j) ∧
  g w P+T<(∑ j,∑ i,w i j) ∧ ∀ Q:R,0∉Q → g a Q≤g a P → g w Q≤c
Case = P (row set, 0 ∉ P, C P ≠ ∅ since g a P ≥ lo > 0); hyps lo≤g a P, g a P≤hi, g a P=v, P.card ≤ n, ¬ (P.card ≤ n),
(0 = 0) are used, others DROPPED (a superset of cases: sound for closure).  Certificate = an integer table w (a witness)
for s = g a P: valid iff support ⊆ supp a and g w Q ≤ c for EVERY Q ∌ 0 with g a Q ≤ s (exact enumeration, cc_dfs.c);
value = Σw − g w P (> T closes P).  A table valid for s closes every P with g a P ≤ s and value > T (sweep).
LP: max Σw − g w P over w ≥ 0 on supp a, constraint generation with exact separation; floor -> integer table."""
import re, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import cc_box
from cc_engine import NotShape, binder_split, top_lets, row_conds, forall_glue, read_main

NAME, FAMILY = 'pwindow', 'ag25_other'
AG = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625,
      142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433,
      538452098, 539017476, 541132296, 545392688]
LEAD = (r'(?:open Finset in\s*)?let M:List ℕ:=\[([\d,]+)\]\s*let R:=Finset \(Fin 25\)\s*let W:=Fin 25 → Fin 30 → ℕ\s*'
        r'let C \(P:R\):=univ\.filter fun j:Fin 30=>∀i∈P,\(M\.getD i\.val 0\)\.testBit j\.val=false\s*'
        r'let g \(w:W\) \(P:R\):=∑j∈C P,∑i∈P,w i j\s*let a:W:=\s*let D:List \(List ℕ\):=(\[\[[\d,\[\]]*\]\])\s*'
        r'let R:List \(ℕ × ℕ\):=(\[[\d,() ]*\])\s*let q \(j:ℕ\):=\((\[[\d,]*\]):List ℕ\)\.getD j 0\s*'
        r'fun i j=>let p:=R\.getD i\.val \((\d+),(\d+)\)\s*\(D\.getD p\.1 \[\]\)\.getD \(\(q\^\[p\.2\]\) j\.val\) 0\s*$')
TAIL = (r'∃ w:W,\(∀i j,0<w i j → 0<a i j\) ∧ g w P\+(\d+)<\(∑ j,∑ i,w i j\) ∧ '
        r'∀ Q:R,0∉Q → g a Q≤g a P → g w Q≤(\d+)$')
HYP = [(r'(\d+)≤g a P', 'lo'), (r'g a P≤(\d+)', 'hi'), (r'g a P=(\d+)', 'eq'), (r'P\.card ≤ (\d+)', 'cle'),
       (r'¬ \(P\.card ≤ (\d+)\)', 'cgt'), (r'\(0 = 0\)', 'true')]
FULL = (1 << 30) - 1


def gt(l, k, d):
    return l[k] if 0 <= k < len(l) else d


class Problem:
    def __init__(self, main, **kw):
        self.name, self.stmt = read_main(main)
        sp_ = self.stmt and binder_split(self.stmt, r'(?m)^∀ P:R,')
        if not sp_:
            raise NotShape('no line starting with ∀ P:R,')
        self.lead, _, rest = sp_
        m = re.fullmatch(LEAD, self.lead.strip(), re.S)
        if not m or [int(x) for x in m.group(1).split(',')] != AG:
            raise NotShape('leading lets are not the M/R/W/C/g/a(D,R,q) table form')
        D, Rl, q = eval(m.group(2)), eval(m.group(3)), eval(m.group(4))   # digit/bracket lists only (regex-checked)
        dflt = (int(m.group(5)), int(m.group(6)))

        def qit(n, j):
            for _ in range(n):
                j = gt(q, j, 0)
            return j
        self.a = np.array([[gt(gt(D, gt(Rl, i, dflt)[0], []), qit(gt(Rl, i, dflt)[1], j), 0) for j in range(30)]
                           for i in range(25)], dtype=np.int64)
        body = ' '.join(rest.split())
        hs = [h.strip() for h in body.split(' → ')]
        k = next((i for i, h in enumerate(hs) if h.startswith('∃ w:W')), None)
        tm = k is not None and re.fullmatch(TAIL, ' → '.join(hs[k:]))
        if not tm:
            raise NotShape('conclusion is not the ∃ w:W window form')
        self.T, self.cap = int(tm.group(1)), int(tm.group(2))
        self.hyp, self.dropped = [], []
        for h in hs[:k]:
            if h == '0∉P':
                self.hyp.append(('out', 0)); continue
            rows = [re.fullmatch(r'\(\((\d+) : Fin 25\) (∈|∉) P\)', x) for x in h.strip()[1:-1].split(' ∧ ')] \
                if h.startswith('((') else [None]
            if all(rows):   # a casecensus child's row condition
                self.hyp += [('in' if m.group(2) == '∈' else 'out', int(m.group(1))) for m in rows]; continue
            r = next(((kind, int(mm.group(1)) if mm.groups() else 0) for rx, kind in HYP
                      for mm in [re.fullmatch(rx, h)] if mm), None)
            (self.hyp.append(r) if r else self.dropped.append(h))
        if ('out', 0) not in self.hyp:
            raise NotShape('no hypothesis 0∉P')
        self.Z = [FULL & ~x for x in AG]
        if any(self.a[i, j] > 0 and not self.Z[i] >> j & 1 for i in range(25) for j in range(30)) or self.a[0].any():
            raise NotShape('a has weight on a nonzero cell or on row 0 (LP unbounded: prove directly)')
        if not any(t in ('lo', 'eq') and v >= 1 for t, v in self.hyp):
            raise NotShape('no positive lower bound on g a P (P with g a P = 0 would be cases too)')
        lo = max(v for t, v in self.hyp if t in ('lo', 'eq'))
        hi = min([v for t, v in self.hyp if t in ('hi', 'eq')] + [int(self.a.sum())])
        n, out, _, _ = cc_box.enum(self.a, self.Z, FULL & ~1 & ((1 << 25) - 1), lo - 0.5, A=self.a, acap=hi + 0.5, kmax=200000)
        if n < 0 or n > 200000:
            raise NotShape(f'{n} cases: too many')
        ok = lambda S: all({'cle': bin(S).count('1') <= v, 'cgt': bin(S).count('1') > v, 'in': bool(S >> v & 1),
                            'out': not S >> v & 1}.get(t, True) for t, v in self.hyp)
        self.sval = {S: int(round(v)) for v, S, C in out if ok(S)}
        self.cases = sorted(self.sval)
        dp = self.dp_count(lo, hi, ok)
        if dp != set(self.cases):
            raise NotShape(f'case enumeration check failed ({len(dp)} vs {len(self.cases)})')
        if not self.cases:
            raise NotShape('no case P (vacuous: prove directly)')
        self.family, self.branches = FAMILY, [0]
        import hashlib
        self.key = 'pw1-' + hashlib.sha256(repr((self.a.tolist(), self.T, self.cap)).encode()).hexdigest()[:16]
        self.lets = top_lets(self.lead)
        self.cells = [(i, j) for i in range(25) for j in range(30) if self.a[i, j] > 0]
        self.pool = {}

    def dp_count(self, lo, hi, ok):
        """independent enumeration (numpy subset DP, rows 1..15 x rows 16..24): the set of P (bitmask) in the window"""
        L, cs = np.full(1, FULL, dtype=np.int64), np.zeros((1, 30), dtype=np.int64)
        for r in range(1, 16):
            L, cs = np.concatenate([L, L & self.Z[r]]), np.concatenate([cs, cs + self.a[r]])
        out = set()
        for h in range(1 << 9):
            Lh, ch = FULL, np.zeros(30, dtype=np.int64)
            for b in range(9):
                if h >> b & 1:
                    Lh &= self.Z[16 + b]; ch = ch + self.a[16 + b]
            Lx = L & Lh
            val = ((cs + ch) * ((Lx[:, None] >> np.arange(30)) & 1)).sum(1)
            for k in np.nonzero((Lx != 0) & (val >= lo) & (val <= hi))[0].tolist():
                S = (k << 1) | (h << 16)
                if S and ok(S):
                    out.add(S)
        return out

    def head(self):
        return f'{len(self.cases)} P (0∉P, hyps {self.hyp}), target g w P+{self.T}<Σw, g w Q≤{self.cap}'

    def case_desc(self):
        return f'P with {self.hyp}'

    def case_rows(self, S):
        return [i for i in range(25) if S >> i & 1]

    def case_txt(self, S):
        return f'P={self.case_rows(S)} (g a P={self.sval[S]})'

    def branch_txt(self, bi):
        return 'witness table'

    def branch_cases(self, bi):
        return self.cases

    def init_closed(self, bi):
        return set()

    def K(self, bi, G=None):
        return float(self.T)

    def groups(self, bi, opts):
        """P sharing all rows but the last (lex order), <= PW_GMAX (3) per group: one table often fits 2-3 such P
        (dc27: pair 29438 > 29000; 4 lex-adjacent P 28559 fails); failed groups are bisected by the engine"""
        import os
        gm, out, cur, ck = int(os.environ.get('PW_GMAX', 3)), [], [], None
        for S in sorted(opts, key=self.case_rows):
            k = tuple(self.case_rows(S)[:-1])
            if (k != ck or len(cur) >= gm) and cur:
                out.append(cur); cur = []
            ck = k; cur.append(S)
        return out + ([cur] if cur else [])

    def needs_root(self, bi, cdir):
        return False

    def root_done(self, bi, r, cdir):
        pass

    def boxrow(self, S, C):
        return np.array([1.0 if (S >> i & 1 and C >> j & 1) else 0.0 for i, j in self.cells])

    def colsof(self, S):
        c = FULL
        for i in range(25):
            if S >> i & 1:
                c &= self.Z[i]
        return c

    def solve(self, bi, G, rounds=25):
        """single P: max Σw − g w P; group: max t, t <= Σw − g w P_k for every P_k (one table for the group)"""
        t0, s = time.time(), max(self.gaP(S) for S in G)
        if s not in self.pool:   # start: single rows + every Q with s - 8 <= g a Q <= s (the near-tight boxes)
            n, out, _, _ = cc_box.enum(self.a, self.Z, FULL & ~1 & ((1 << 25) - 1), s - 8.5, A=self.a, acap=s + 0.5,
                                       kmax=20000)
            self.pool[s] = [(1 << i, self.Z[i]) for i in range(1, 25)] + [(S, C) for v, S, C in out]
        pool, nc, grp = self.pool[s], len(self.cells), len(G) > 1
        rows = [self.boxrow(S, C) for S, C in pool]
        objs = [1.0 - self.boxrow(S, self.colsof(S)) for S in G]
        c = np.concatenate([np.zeros(nc), [-1.0]]) if grp else -objs[0]
        bnd = [(0, self.T + self.cap)] * nc + ([(None, None)] if grp else [])
        it, lpv, conv, r = 0, None, False, None
        while it < 3 * rounds:
            it += 1
            A = np.array(rows)
            if grp:
                A = np.vstack([np.hstack([A, np.zeros((len(rows), 1))]), np.hstack([-np.array(objs), np.ones((len(G), 1))])])
            b = np.concatenate([np.full(len(rows), float(self.cap)), np.zeros(len(G) if grp else 0)])
            r = linprog(c, A_ub=sp.csr_matrix(A), b_ub=b, bounds=bnd, method='highs-ipm')
            if r.status != 0:
                break
            lpv = -r.fun
            W = np.zeros((25, 30))
            for k, (i, j) in enumerate(self.cells):
                W[i, j] = r.x[k]
            n, out, _, _ = cc_box.enum(W, self.Z, FULL & ~1 & ((1 << 25) - 1), self.cap + 1e-7, A=self.a, acap=s, kmax=2000)
            if n == 0:
                conv = True; break
            seen = set(pool)
            for v, S, C in out:
                if (S, C) not in seen:
                    pool.append((S, C)); rows.append(self.boxrow(S, C)); seen.add((S, C))
        w = np.zeros((25, 30), dtype=np.int64)
        if lpv is not None:
            for k, (i, j) in enumerate(self.cells):
                w[i, j] = int(np.floor(r.x[k] + 1e-9))
        cert = {'w': w, 's': np.int64(s)}
        lb = self.check(bi, list(G), cert)
        low = (not grp and conv and lpv is not None and lpv <= self.T and not (r.x >= self.T + self.cap - 1e-6).any())
        return dict(lb=lb, cert=cert, exact=lpv if low else None, rounds=it if (low or grp or lb > self.T) else 99,
                    sec=time.time() - t0, note=f'LP {lpv}')

    def gaP(self, S):
        """g a P for any P (also P of another unit with the same model, e.g. an imported group certificate)"""
        if S in self.sval:
            return self.sval[S]
        C = self.colsof(S)
        return int(sum(self.a[i, j] for i in range(25) if S >> i & 1 for j in range(30) if C >> j & 1))

    def margin(self, w, S):
        C = self.colsof(S)
        return int(w.sum()) - sum(int(w[i, j]) for i in range(25) if S >> i & 1 for j in range(30) if C >> j & 1)

    def valid(self, w, s):
        if (w < 0).any() or ((w > 0) & (self.a <= 0)).any():
            return False
        n, _, _, _ = cc_box.enum(w.astype(np.float64), self.Z, FULL & ~1 & ((1 << 25) - 1), float(self.cap),
                                 A=self.a, acap=float(s), kmax=1)
        return n == 0

    def check(self, bi, G, c):
        w, s = np.asarray(c['w'], dtype=np.int64), int(c['s'])
        if any(self.gaP(S) > s for S in G) or not self.valid(w, s):
            return -1.0
        return float(min(self.margin(w, S) for S in G))

    def credit(self, bi, c):
        return [0]

    def sweep(self, bi, c, cases):
        w, s = np.asarray(c['w'], dtype=np.int64), int(c['s'])
        return [S for S in cases if self.sval[S] <= s and self.margin(w, S) > self.T]

    def children(self, chain):
        rest = self.stmt[len(self.lead) + len('∀ P:R,'):]
        return [self.lead + f'∀ P:R,({c}) → ' + rest for c in row_conds('P', chain)]

    def glue(self, chain, hc):
        return forall_glue(self.lets, 'P', chain, hc)

    def recut_block(self):
        import os
        if any(t == 'in' or (t == 'out' and v) for t, v in self.hyp) and not os.environ.get('CX_RECUT'):
            return 'P already carries row conditions (a casecensus child?)'

    def low_txt(self, bi, S, v):
        return f'case {self.case_txt(S)}: exact LP max Σw − g w P = {v:.2f} <= {self.T}'

    def cut_var(self):
        return 'P'

    def model_json(self):
        return {'key': self.key, 'adapter': NAME, 'cases': len(self.cases), 'hyp': self.hyp, 'dropped': self.dropped,
                'T': self.T, 'cap': self.cap}

    def cut_extra(self):
        return {}

    def row_note(self, res, n):
        return (f'ag25_other pwindow {self.hyp}: casecensus {res["children"]}-child cut by P rows '
                f'{"/".join(map(str, res["chain"]))} (all {n} P have an exactly checked integer witness table)')

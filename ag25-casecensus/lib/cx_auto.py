#!/usr/bin/env python3
"""cx_auto.py — coverx_cut driver: complete per-option residual LP census + certified <= 4-child row cut for AG25
cover_exclusion 'P B R' units (owner-approved build 2026-12-20; python3 -I; never touches the hub).

  cx_auto.py auto <Main.lean> <outdir> [--id ID12] [--slot T] [-j N] [--budget S] [--no-compile] [--register]
  cx_auto.py census <Main.lean> [--id ID12] [--slot T] [-j N] [--budget S]      (census only, no cut)
  cx_auto.py info <Main.lean>                                                    (parse + option counts per slot)
  cx_auto.py mkmain <id12> <out.lean>          (Main.lean from the task dir, else kb statement.txt + pack theorem name)

Steps (auto): parse (cx_parse.py; exit 2 NOT-THIS-SHAPE) -> branch slot t0 (the constrained slot with the fewest
options, or --slot) -> census under work/kb/cover_exclusion/<id12>/census/ (resumable: one certificate file per closed
option group; certificates of other units with the same LP model are imported) -> every option of every F branch
closed (certified dual LB > K) -> children by row membership of R t0 (<= 4, balanced by-cases chain over rows) ->
split/ (split.json, Split.lean, SplitAx.lean, kids.lean, plan.txt, ev.py, child<k>/Main.lean) compiled with
lib/lean_check.sh -> exit 5, last line 'SPLIT READY <outdir>/split …'.
Exit: 2 not this shape / vacuous | 3 an option's exact LP <= K on a statement with no dropped conjunct (LOW: option +
value, refutation candidate) | 4 census incomplete (budget), LOW on a relaxed LP (dropped conjuncts), or build/compile
failure | 5 split ready.
Env: CX_J (max LP processes, default 5; also capped by 10 - load), CX_BUDGET (census seconds, default 2700),
CX_GMAX (first group size, default 16), CX_MARGIN (early stop at K + margin, default 0.05), HOME_AGENT (home agent for
the retake row).
"""
import glob, hashlib, json, os, re, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import numpy as np  # noqa: E402
import ag25 as g  # noqa: E402
import cx_parse as CP  # noqa: E402
import cx_lp as X  # noqa: E402

OG = os.environ.get('PNP_WORK', os.path.abspath('pnp_work'))
KB = OG + '/work/kb/cover_exclusion'
LEANCQ = os.environ.get('LEAN_CHECK') or next((p for p in (os.path.join(HERE, 'lib', 'lean_check.sh'), os.path.join(HERE, 'lean_check.sh')) if os.path.exists(p)), 'lean_check.sh')
VERSION = 'cx3'
GMAX = int(os.environ.get('CX_GMAX', 16))
MARGIN = float(os.environ.get('CX_MARGIN', 0.05))
TOL = 1e-6
LOGF = [None]


def log(*a):
    s = time.strftime('%H:%M:%S ') + ' '.join(str(x) for x in a)
    if LOGF[0]:
        with open(LOGF[0], 'a') as f:
            f.write(s + '\n')
    print(s, file=sys.stderr, flush=True)


def unit_id(main, given=None):
    if given:
        return given[:12]
    if os.environ.get('AG25_ID'):
        return os.environ['AG25_ID'][:12]
    m = re.findall(r'[0-9a-f]{12,}', os.path.abspath(main))
    return m[-1][:12] if m else 'unknown00000'


def model_key(spec, t0):
    """LP model identity: everything but slot t0's own conditions (they only select options)"""
    sl = {str(t): v for t, v in sorted(spec['slot'].items()) if t != t0}
    F = spec['flists'][spec['F']] if spec['F'] else None
    d = [VERSION, spec['Bmask'], spec['a'], spec['pins'], sl, F, t0, spec['nslot'], spec['deg']]
    return hashlib.sha256(json.dumps(d, default=str).encode()).hexdigest()[:16]


def choose_slot(spec, forced=None):
    cnt = {t: len(X.options(spec, t)) for t in range(spec['nslot']) if X.constrained(spec, t)}
    if forced is not None:
        return forced, cnt
    ok = {t: n for t, n in cnt.items() if n >= 2}
    if not ok:
        return None, cnt
    return min(ok, key=lambda t: (ok[t], t)), cnt


class Census:
    """certificates: census/certs/<fi>_<gkey>.npz (G block indices, yidx, yval, lb, exact, grow) + census/certs.tsv"""

    def __init__(self, spec, t0, cdir):
        self.spec, self.t0, self.cdir = spec, t0, cdir
        self.key = model_key(spec, t0)
        os.makedirs(cdir + '/certs', exist_ok=True)
        self.opts = X.options(spec, t0)
        self.fb = X.fbranches(spec)
        # options a branch cannot hold (t* = t0 holds only f) are closed in it from the start
        self.closed = [set(self.opts) - set(X.branch_opts(spec, t0, br, self.opts)) for br in self.fb]
        self.models = {}
        for bi, br in enumerate(self.fb):
            M = X.Model(spec, t0, br)
            if M.void:
                self.closed[bi] = set(self.opts)
            else:
                self.models[bi] = M
        self.credit = X.credit_map(self.models)
        self.low = {}
        mj = cdir + '/model.json'
        old = json.load(open(mj)) if os.path.exists(mj) else None
        if old and old.get('key') != self.key:
            log(f'census model changed ({old.get("key")} -> {self.key}): old certificates moved to certs.old-{old.get("key")}')
            os.rename(cdir + '/certs', cdir + f'/certs.old-{old.get("key")}'); os.makedirs(cdir + '/certs')
        json.dump({'key': self.key, 't0': t0, 'slot': CP.slot_desc(spec, t0), 'options': len(self.opts),
                   'fbranches': [X.br_txt(br) for br in self.fb], 'K': spec['nslot'] - (spec['F'] is not None),
                   'dropped': spec['dropped'], 'version': VERSION}, open(mj, 'w'))
        self.import_siblings()
        for f in glob.glob(cdir + '/certs/*.npz'):
            self.add_cert_file(f)

    def import_siblings(self):
        n = 0
        for mj in glob.glob(KB + '/*/census/model.json'):
            d = os.path.dirname(mj)
            if d == self.cdir:
                continue
            try:
                if json.load(open(mj)).get('key') != self.key:
                    continue
            except Exception:
                continue
            for f in glob.glob(d + '/certs/*.npz'):
                dst = self.cdir + '/certs/' + os.path.basename(f)
                if not os.path.exists(dst):
                    shutil.copy(f, dst); n += 1
        if n:
            log(f'imported {n} certificates from sibling censuses (same model {self.key})')

    def add_cert_file(self, f):
        z = np.load(f)
        if float(z['lb']) > self.K(int(z['fi'])) + TOL:
            self.credit_closed(int(z['fi']), [int(k) for k in z['G']], bool(int(z['grow'])))

    def credit_closed(self, fi, G, grow):
        for bj, gok in self.credit.get(fi, [(fi, True)]):
            if bj == fi or gok or not grow:
                self.closed[bj].update(G)

    def K(self, fi):
        return self.spec['nslot'] - (self.fb[fi][0] is not None)

    def save(self, fi, G, r):
        G = sorted(int(k) for k in G)
        gk = hashlib.sha1(json.dumps(G).encode()).hexdigest()[:12]
        y = r['y']
        nz = np.nonzero(y > 0)[0]
        fn = f'{self.cdir}/certs/{fi}_{gk}.npz'
        np.savez_compressed(fn, fi=fi, G=np.array(G), yidx=nz, yval=y[nz], lb=r['lb'],
                            exact=-1.0 if r['exact'] is None else r['exact'], grow=int(r['grow']), ny=len(y))
        with open(self.cdir + '/certs.tsv', 'a') as fh:
            fh.write(f'{fi}\t{gk}\t{len(G)}\t{r["lb"]:.4f}\t{r["exact"]}\t{r["sec"]:.1f}\t{os.path.basename(fn)}\n')
        self.credit_closed(fi, G, bool(r['grow']))

    def open_opts(self, fi):
        return [o for o in self.opts if o not in self.closed[fi]]

    def status(self):
        n = len(self.opts)
        done = sum(1 for o in self.opts if all(o in c for c, f in zip(self.closed, self.fb)))
        return done, n


def first_groups(opts, spec, t0):
    """lex-adjacent groups: same leading rows besides the pin row (all but the last, at most two), chunked to <= GMAX"""
    B = X.base()
    pr = spec['pins'][t0][0] if t0 < len(spec['pins']) else -1
    out, cur, ck = [], [], None
    for o in opts:
        rows = [r for r in g.bits(int(B['P'][o])) if r != pr]
        k = tuple(rows[:min(2, max(0, len(rows) - 1))])   # 3 non-pin rows: first two; 2: first one; 1: none
        if (k != ck or len(cur) >= GMAX) and cur:
            out.append(cur); cur = []
        ck = k; cur.append(o)
    if cur:
        out.append(cur)
    return out


_W = {}


def _work(args):
    fi, G, target, rounds = args
    M = _W['models'][fi]
    r = M.solve(G, target=target, rounds=rounds)
    r.pop('actset', None)
    return fi, G, r


def _root(args):
    fi, G = args
    M = _W['models'][fi]
    r = M.root(G)
    return fi, r['lb'], r['exact'], r['rounds'], r['sec'], sorted(M.act0), M.y0, r['grow']


def run_census(cen, budget, J):
    import multiprocessing as mp
    t_start = time.time()
    spec, t0 = cen.spec, cen.t0
    models, todo = {}, []
    for fi, br in enumerate(cen.fb):
        if fi in cen.models and cen.open_opts(fi):
            models[fi] = cen.models[fi]
    if not models:
        return 'done'
    _W['models'] = models
    ctx = mp.get_context('fork')
    # root LPs (cached in census/root_<fi>.npz: tight active set of the root optimum)
    need = []
    for fi, M in models.items():
        rf = f'{cen.cdir}/root_{cen.key}_{fi}.npz'
        if os.path.exists(rf):
            z = np.load(rf)
            if int(z['n']) == M.n:
                M.act0 = set(int(k) for k in z['act']); M.y0 = z['y']; continue
        need.append(fi)
    if need:
        log(f'root LPs for branches {need} ({min(J, len(need))} processes)')
        with ctx.Pool(min(J, len(need))) as pool:
            for fi, lb, ex, rd, sec, act, y0, grow in pool.imap_unordered(
                    _root, [(fi, X.branch_opts(spec, t0, cen.fb[fi], cen.opts)) for fi in need]):
                M = models[fi]; M.act0 = set(act); M.y0 = y0
                if lb > M.K + TOL:
                    cen.save(fi, X.branch_opts(spec, t0, cen.fb[fi], cen.opts),
                             {'lb': lb, 'y': y0, 'exact': ex, 'grow': grow, 'sec': sec})
                    log(f'branch {fi}: root LB {lb:.4f} > K {M.K}: every option of this branch closed by the root')
                np.savez_compressed(f'{cen.cdir}/root_{cen.key}_{fi}.npz', act=np.array(act), y=y0, n=M.n, lb=lb)
                log(f'branch {fi} ({X.br_txt(cen.fb[fi])}): K {M.K}, root LP '
                    f'{ex if ex is not None else "~%.4f" % lb} ({rd} rounds, {sec:.0f} s), '
                    f'rows {M.n} ({M.names[-1] if M.names[-1].startswith("s") else "no slot rows"} last), tight blocks {len(act)}')
    for fi in models:
        todo += [(fi, G) for G in first_groups(cen.open_opts(fi), spec, t0)]
    _W['models'] = models
    if not todo:
        return 'done'
    log(f'census: {len(todo)} groups, {J} processes, budget {budget:.0f} s')
    Jmax = J if os.environ.get('CX_FIXEDJ') else max(J, int(os.environ.get('CX_J', 5)))
    pool = ctx.Pool(Jmax)
    jcur, jt = J, time.time()
    pend = {}
    low = None
    nlp = 0
    seq = [0]

    def submit(fi, G, rounds=25):
        M = models[fi]
        seq[0] += 1
        pend[seq[0]] = pool.apply_async(_work, ((fi, G, M.K + MARGIN, rounds),))

    q = list(todo)
    try:
        while (q or pend) and low is None:
            if time.time() - jt > 60:   # load-aware: feed at most 10 - load LPs at once (>= 1, <= Jmax)
                jn = max(1, min(Jmax, int(10 - os.getloadavg()[0] + len(pend))))
                if jn != jcur:
                    log(f'  load {os.getloadavg()[0]:.1f}: {jn} concurrent LPs')
                jcur, jt = jn, time.time()
            while q and len(pend) < jcur and time.time() - t_start < budget:
                fi, G = q.pop(0)
                G = [o for o in G if o not in cen.closed[fi]]
                if G:
                    submit(fi, G)
            if not pend:
                break
            time.sleep(0.2)
            for k in list(pend):
                a = pend[k]
                if not a.ready():
                    continue
                del pend[k]
                fi, G, r = a.get()
                nlp += 1
                if nlp % 25 == 0:
                    d, n = cen.status()
                    log(f'  {nlp} LPs, {d}/{n} options closed, {time.time() - t_start:.0f} s')
                K = models[fi].K
                if r['lb'] > K + TOL:
                    cen.save(fi, G, r)
                elif len(G) > 1:
                    h = len(G) // 2
                    q[:0] = [(fi, G[:h]), (fi, G[h:])]
                elif r['exact'] is not None:
                    low = (fi, G[0], r['exact'])
                else:
                    if r['rounds'] < 60:
                        submit(fi, G, 80)
                    else:
                        cen.low[(fi, G[0])] = r['lb']
                        log(f'option {g.bits(int(X.base()["P"][G[0]]))} F{fi}: LP not converged, LB {r["lb"]:.4f}')
            if time.time() - t_start > budget and not pend:
                break
    finally:
        pool.terminate(); pool.join()
    if low:
        cen.low[(low[0], low[1])] = low[2]
        return 'low', low
    return 'done' if cen.status()[0] == cen.status()[1] else 'budget'


def j_procs():
    J = int(os.environ.get('CX_J', 5))
    try:
        la = os.getloadavg()[0]
    except OSError:
        la = 0
    return max(1, min(J, int(10 - la))), la


def open_structure(cen):
    """short text of the open options: by first non-pin row"""
    B = X.base()
    pr = cen.spec['pins'][cen.t0][0] if cen.t0 < len(cen.spec['pins']) else -1
    from collections import Counter
    c = Counter()
    for o in cen.opts:
        if not all(o in cl for cl in cen.closed):
            rows = [r for r in g.bits(int(B['P'][o])) if r != pr]
            c[rows[0] if rows else -1] += 1
    return ', '.join(f'row {r}: {n}' for r, n in sorted(c.items())) or 'none'


# ---------------------------------------------------------------- cut ---------------------------------------------
def choose_rows(cen, F):
    """by-cases chain r1, r2, … (len F-1): child k = r1..r_{k-1} ∉ R t0, r_k ∈ R t0; last child = all ∉.
    Minimise the largest child, every child non-empty."""
    B = X.base()
    rows = [set(g.bits(int(B['P'][o]))) for o in cen.opts]
    n = len(rows)
    cand = [r for r in range(25) if 0 < sum(r in s for s in rows) < n]
    best = None

    def rec(chain, rest):
        nonlocal best
        if len(chain) == F - 1 or not rest:
            if len(chain) == 0:
                return
            sizes = []
            left = list(range(n))
            for r in chain:
                sizes.append(sum(1 for i in left if r in rows[i])); left = [i for i in left if r not in rows[i]]
            sizes.append(len(left))
            if min(sizes) == 0:
                return
            key = (max(sizes), -len(sizes))
            if best is None or key < best[0]:
                best = (key, list(chain), sizes)
            return
        left = rest
        for r in cand:
            if r in chain:
                continue
            k = sum(1 for i in left if r in rows[i])
            if 0 < k < len(left):
                rec(chain + [r], [i for i in left if r not in rows[i]])
    rec([], list(range(n)))
    return best


def find_name(main, tid, spec):
    dirs = [os.path.dirname(os.path.abspath(main))]
    if tid:
        dirs += glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/agents/*/tasks/pnp/{tid}*') + glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/tasks/pnp/{tid}*')
    for d in dirs:
        try:
            j = json.load(open(d + '/split.json'))
            m = re.search(r'theorem (\S+) :', j.get('lean', ''))
            if m and '<child 1>' in j['lean']:
                return m.group(1), d + '/split.json'
        except Exception:
            pass
    return spec['name'].replace('OG.S', 'OG.Split.S', 1), None


def find_rules(main, tid):
    sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
    import taskrules as cd_auto  # depth / char limit / fan-out from the task folder
    depth, lim = cd_auto.find_rules(main, tid)
    return depth, lim, cd_auto.find_fanout(main, tid)


def leancq(path):
    r = subprocess.run([LEANCQ, path], capture_output=True, text=True)
    log_ = path[:-5] + '.compile.log'
    txt = open(log_, errors='replace').read() if os.path.exists(log_) else r.stdout + r.stderr
    ax = re.search(r"depends on axioms: \[([^\]]*)\]", txt)
    errs = [l for l in txt.splitlines() if ': error' in l]
    ut = re.search(r'User time \(seconds\): ([\d.]+)', txt)
    return r.returncode, errs, (ax.group(1) if ax else None), (float(ut.group(1)) if ut else None)


def chain_conds(t0, chain):
    conds = []
    for k in range(len(chain) + 1):
        cs = [f'(({r} : Fin 25) ∉ R {t0})' for r in chain[:k]]
        if k < len(chain):
            cs.append(f'(({chain[k]} : Fin 25) ∈ R {t0})')
        conds.append(' ∧ '.join(cs))
    return conds


def children_for(spec, t0, chain):
    """child k = the task's leading lets verbatim + '¬ ∃ B R, (cond_k) ∧ <original body>'; fixed-B forms (cx_parse
    parse_fixed): '¬ ∃ R : T, (cond_k) ∧ <body>' / '∀ R : T, (cond_k) → <body>' (an untyped '∀ R,' gets its type)"""
    final = spec['final']
    form = spec.get('form')
    if form in ('nexR', 'allR'):
        rest = final[len(spec['binder']):]
        sp_ = rest[:len(rest) - len(rest.lstrip())]
        op = ' ∧ ' if form == 'nexR' else ' → '
        return [spec['lead'] + spec['binder_typed'] + sp_ + f'({c}){op}' + rest[len(sp_):] for c in chain_conds(t0, chain)]
    m = re.match(r'¬ ∃ B R,\s*', final)
    return [spec['lead'] + final[:m.end()] + f'({c}) ∧ ' + final[m.end():] for c in chain_conds(t0, chain)]


def glue_for(spec, t0, chain, hc):
    """Split.lean proof body: intro the children + lets, by_cases chain over rows of R t0, each case one child"""
    form = spec.get('form')
    w = 'R' if form in ('nexR', 'allR') else 'B, R'
    ind = '  '
    body = [f'  intro {" ".join(hc)} {" ".join(spec["lets"])}' + (' R' if form == 'allR' else ''),
            f'  rintro ⟨{w}, hcx⟩', f'  by_cases ecx0 : ({chain[0]} : Fin 25) ∈ R {t0}']
    if form == 'allR':
        del body[1]

    def ex(h, arg):
        return f'exact {h} R {arg}' if form == 'allR' else f'exact {h} ⟨{w}, {arg}, hcx⟩'
    for k in range(len(chain)):
        prev = [f'ecx{i}' for i in range(k + 1)]
        arg = '⟨' + ', '.join(prev) + '⟩' if k else 'ecx0'
        body.append(f'{ind}· {ex(hc[k], arg)}')
        if k + 1 < len(chain):
            body.append(f'{ind}· by_cases ecx{k + 1} : ({chain[k + 1]} : Fin 25) ∈ R {t0}')
            ind += '  '
        else:
            arg = '⟨' + ', '.join(prev) + '⟩' if len(prev) > 1 else prev[0]
            body.append(f'{ind}· {ex(hc[k + 1], arg)}')
    return body


def write_split(main, tid, spec, cen, out, compile_=True):
    sd = os.path.join(out, 'split')
    if os.path.isdir(sd):
        shutil.rmtree(sd)
    os.makedirs(sd)
    depth, lim, fan = find_rules(main, tid)
    if depth is not None and depth >= 8:   # hub over-depth cap allows children at depth 8 (fb4066494599, 2026-12-20)
        return None, f'parent depth {depth} >= 8: no further cut'
    F = min(4, fan)
    ch = choose_rows(cen, F)
    if ch is None:
        return None, 'no row chain splits the options into >= 2 non-empty children'
    _, chain, sizes = ch
    t0 = cen.t0
    conds = chain_conds(t0, chain)
    lead = spec['lead']
    children = children_for(spec, t0, chain)
    bad = []
    if len(set(children)) != len(children) or spec['stmt'] in children:
        bad.append('children not distinct')
    for k, c in enumerate(children, 1):
        if re.search(r'\bmatch\b|\bby\b|--|/-|"|«|\bsorry\b', c):
            bad.append(f'child {k}: forbidden token')
        if len(c) - len(lead) > lim:
            bad.append(f'child {k}: {len(c) - len(lead)} chars outside the leading text > {lim}')
    if bad:
        return None, '; '.join(bad)
    name, tmpl = find_name(main, tid, spec)
    hc = [f'hC{k}' for k in range(1, len(children) + 1)]
    body = glue_for(spec, t0, chain, hc)
    lean = ('import Mathlib\n\n' + f'theorem {name} : ' + ''.join(f'({c}) → ' for c in children)
            + f'({spec["stmt"]}) := by\n' + '\n'.join(body) + '\n')
    open(sd + '/Split.lean', 'w').write(lean)
    open(sd + '/SplitAx.lean', 'w').write(lean + f'\n#print axioms {name}\n')
    open(sd + '/kids.lean', 'w').write('import Mathlib\n\n' + ''.join(
        f'theorem CXKid{k} : ({c}) := by\n  sorry\n\n' for k, c in enumerate(children, 1)))
    for k, c in enumerate(children, 1):
        os.makedirs(f'{sd}/child{k}', exist_ok=True)
        open(f'{sd}/child{k}/Main.lean', 'w').write(f'import Mathlib\n\ntheorem {spec["name"]}_c{k} : {c} := by\n  sorry\n')
    shutil.copy(main, sd + '/parent.lean')
    json.dump({'og_split': 1, 'children': children, 'lean': lean}, open(sd + '/split.json', 'w'), ensure_ascii=False)
    json.dump({'t0': t0, 'chain': chain, 'sizes': sizes, 'census': cen.cdir, 'key': cen.key, 'id': tid},
              open(sd + '/cut.json', 'w'))
    evp = sd + '/ev.py'
    open(evp, 'w').write(
        '# coverx_cut evidence check (exit 0 only on complete evidence): re-derives the slot options from parent.lean,\n'
        '# re-checks every stored dual certificate against all 360,905 maximal blocks and the split children.\n'
        'import subprocess, sys\n'
        f'sys.exit(subprocess.call(["python3", "-I", "{HERE}/cx_ev.py", "{sd}"]))\n')
    plan = [f'coverx_cut certified cut of {tid} ({spec["name"]}): slot R {t0} ({CP.slot_desc(spec, t0)}), '
            f'{len(cen.opts)} options x {len(cen.fb)} branches, all closed (dual LB > K)',
            f'theorem {name} (template {tmpl or "none: from the statement name"}); parent depth {depth}; '
            f'char limit {lim}; fan-out limit {fan}',
            f'dropped conjuncts (relaxed in the LP; children keep them): {spec["dropped"] or "none"}']
    for k, (c, s) in enumerate(zip(conds, sizes), 1):
        plan.append(f'  child {k}: {c}: {s} options; {len(children[k - 1]) - len(lead)} chars outside the leading text')
    res = {'children': len(children), 'sizes': sizes, 'chain': chain, 'bytes': len(lean.encode())}
    if compile_:
        t = time.time()
        rc, errs, ax, ut = leancq(sd + '/SplitAx.lean')
        okax = ax is not None and set(a.strip() for a in ax.split(',') if a.strip()) <= {'propext', 'Classical.choice', 'Quot.sound'}
        plan.append(f'SplitAx.lean: rc {rc}, {len(errs)} errors, axioms [{ax}], user {ut} s, wall {time.time() - t:.0f} s')
        rk, ek, _, uk = leancq(sd + '/kids.lean')
        kerr = [e for e in ek if 'declaration uses' not in e]
        plan.append(f'kids.lean (children elaborate alone, sorry): rc {rk}, {len(kerr)} errors, user {uk} s')
        res.update(compile_rc=rc, axioms=ax, user=ut, kids_rc=rk)
        if rc != 0 or errs or not okax or kerr:
            open(sd + '/plan.txt', 'w').write('\n'.join(plan) + '\n')
            return None, f'compile failed (SplitAx rc {rc}, {errs[:1]}, axioms {ax}; kids {kerr[:1]})'
    ev = subprocess.run(['python3', '-I', evp], capture_output=True, text=True)
    plan.append('ev.py: ' + (ev.stdout.strip().splitlines() or ['?'])[-1] + f' (exit {ev.returncode})')
    open(sd + '/plan.txt', 'w').write('\n'.join(plan) + '\n')
    res['ev_rc'] = ev.returncode
    if ev.returncode != 0:
        return None, 'ev.py failed: ' + (ev.stdout + ev.stderr).strip()[-300:]
    return res, None


def home_agent(main, tid=None):
    """agent whose task dir holds the unit: the Main.lean path, else $OG_HOME/agents/<w>/tasks/pnp/<id>*, else HOME_AGENT"""
    m = re.search(r'/agents/(w\d+)/', os.path.abspath(main))
    if m:
        return m.group(1)
    for d in sorted(glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/agents/w*/tasks/pnp/{tid}*') if tid else []):
        return re.search(r'/agents/(w\d+)/', d).group(1)
    return os.environ.get('HOME_AGENT', 'w6')


def retake_row(main, tid, spec, cen, sd, res):
    vals = []
    return (f'{tid}\t{sd}/split.json\t{home_agent(main, tid)}\tpython3 -I {sd}/ev.py\t{tid} cover_exclusion mask '
            f'{spec["Bmask"]} R{cen.t0} {CP.slot_desc(spec, cen.t0)}: coverx {res["children"]}-child cut by R{cen.t0} rows '
            f'{"/".join(map(str, res["chain"]))} (all {len(cen.opts)} options x {len(cen.fb)} branches residual LP > K)\n')


def register(row, tid):
    path = OG + '/work/retake/splits.tsv'
    lines = open(path).read().splitlines(True)
    if any(l.startswith(tid + '\t') for l in lines):
        log(f'{tid} already in splits.tsv: not registered again')
        return False
    shutil.copy(path, path + '.bak-2026-12-20-coverx') if not os.path.exists(path + '.bak-2026-12-20-coverx') else None
    with open(path + '.tmp', 'w') as f:
        f.writelines(lines + ([row] if row.endswith('\n') else [row + '\n']))
    os.replace(path + '.tmp', path)
    return True


def main_auto(a, cut=True):
    main = os.path.abspath(a.main)
    tid = unit_id(main, a.id)
    try:
        spec = CP.parse(main)
    except CP.NotShape as e:
        print(f'NOT-THIS-SHAPE {e}'); return 2
    if spec['vacuous']:
        print(f'NOT-THIS-SHAPE vacuous statement ({spec["vacuous"]}): prove it directly'); return 2
    t0, cnt = choose_slot(spec, a.slot)
    if t0 is None:
        print(f'NOT-THIS-SHAPE no constrained slot with >= 2 options ({cnt})'); return 2
    cdir = f'{KB}/{tid}/census'
    os.makedirs(cdir, exist_ok=True)
    LOGF[0] = cdir + '/census.log'
    log(f'== {tid} {spec["name"]}: slot R {t0} ({CP.slot_desc(spec, t0)}), option counts {cnt}; F '
        f'{spec["F"]}; dropped {spec["dropped"]}')
    cen = Census(spec, t0, cdir)
    d0, n = cen.status()
    J, la = j_procs()
    if a.j:
        J = min(J, a.j); os.environ['CX_J'] = str(a.j)
    log(f'{n} options x {len(cen.fb)} branches; {d0} already closed (cache); load {la:.1f} -> {J} processes')
    t = time.time()
    st = run_census(cen, a.budget, J)
    d, n = cen.status()
    secs = time.time() - t
    log(f'census {st}: {d}/{n} options closed in {secs:.0f} s')
    open(cdir + '/progress.txt', 'w').write(f'{time.strftime("%FT%TZ", time.gmtime())} {d}/{n} options certified > K '
                                            f'(slot R {t0}, {len(cen.fb)} branches); state {st}\n')
    if isinstance(st, tuple):
        fi, o, v = st[1]
        rows = g.bits(int(X.base()['P'][o]))
        rel = ('no conjunct dropped: the LP relaxes only slot identities, so this option is a refutation CANDIDATE '
               '(exact search on it next)') if not spec['dropped'] else f'LP relaxes the dropped conjuncts {spec["dropped"]}'
        print(f'LOW option R {t0} = {rows} (branch {fi}: {X.br_txt(cen.fb[fi])}): exact LP {v:.4f} <= K {cen.K(fi)}; {d}/{n} options certified; {rel}')
        return 4 if spec['dropped'] else 3   # relaxed LP: not a refutation hint (router 'next', not 'refute')
    if st != 'done':
        print(f'CENSUS INCOMPLETE {d}/{n} options certified > K, open: {open_structure(cen)} (cache {cdir}; rerun resumes)')
        return 4
    if not cut:
        print(f'CENSUS COMPLETE {n}/{n} options certified > K ({cdir})'); return 0
    if any(c[0] == 'row' for c in spec['slot'].get(t0, [])) and not os.environ.get('CX_RECUT'):
        print(f'CENSUS COMPLETE {n}/{n} options certified > K but R {t0} already carries row conditions (a coverx child?): '
              f'no re-cut (CX_RECUT=1 allows it); evidence {cdir}')
        return 4
    os.makedirs(a.outdir, exist_ok=True)
    res, err = write_split(main, tid, spec, cen, a.outdir, compile_=not a.no_compile)
    if err:
        print(f'SPLIT FAILED {err} (census complete {n}/{n}, {cdir})'); return 4
    sd = os.path.join(a.outdir, 'split')
    row = retake_row(main, tid, spec, cen, sd, res)
    open(sd + '/retake_row.tsv', 'w').write(row)
    reg = register(row, tid) if a.register else False
    print(f'SPLIT READY {sd} ({res["children"]} children by R{t0} rows {res["chain"]}, sizes {res["sizes"]}; '
          f'{n}/{n} options x {len(cen.fb)} branches closed; compile user {res.get("user")} s, {res["bytes"]} bytes; '
          f'evidence complete; retake row {"registered" if reg else sd + "/retake_row.tsv"})')
    return 5


def mkmain(tid, out):
    """Main.lean for a kb unit: the task dir's Main.lean when one exists, else kb statement.txt + theorem name from
    pack.json (write.theorem), else a placeholder name (local tests only: Split.lean then has a non-hub name)."""
    tid = tid[:12]
    for p in glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/agents/*/tasks/pnp/{tid}*/Main.lean') + glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/tasks/pnp/{tid}*/Main.lean'):
        shutil.copy(p, out); return p
    st = open(f'{KB}/{tid}/statement.txt').read().rstrip()
    name = 'OG.S' + tid + '0' * 20
    try:
        name = json.load(open(f'{KB}/{tid}/pack.json'))['write']['theorem'] or name
    except Exception:
        pass
    open(out, 'w').write(f'import Mathlib\n\ntheorem {name} : {st} := by\n  sorry\n')
    return f'{KB}/{tid}/statement.txt ({name})'


def main_info(a):
    spec = CP.parse(a.main)
    t0, cnt = choose_slot(spec, a.slot)
    print(json.dumps({'name': spec['name'], 'mask': spec['Bmask'], 'F': spec['F'], 'dropped': spec['dropped'],
                      'vacuous': spec['vacuous'], 'slots': {t: CP.slot_desc(spec, t) for t in cnt}, 'options': cnt,
                      'branch slot': t0}, indent=1, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['auto', 'census', 'info', 'mkmain'])
    ap.add_argument('main')
    ap.add_argument('outdir', nargs='?')
    ap.add_argument('--id')
    ap.add_argument('--slot', type=int)
    ap.add_argument('-j', type=int)
    ap.add_argument('--budget', type=float, default=float(os.environ.get('CX_BUDGET', 2700)))
    ap.add_argument('--no-compile', action='store_true')
    ap.add_argument('--register', action='store_true')
    a = ap.parse_args()
    if a.cmd == 'mkmain':   # cx_auto.py mkmain <id12> <out.lean>
        print(mkmain(a.main, a.outdir)); sys.exit(0)
    if a.cmd == 'info':
        sys.exit(main_info(a))
    if a.cmd == 'auto' and not a.outdir:
        ap.error('auto needs <outdir>')
    sys.exit(main_auto(a, cut=a.cmd == 'auto'))

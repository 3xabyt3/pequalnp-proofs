"""cc_engine.py — casecensus engine: the statement-independent part of a census cut (python3 -I; never touches the hub).

An ADAPTER (adapters/<name>.py) supplies the statement form: match(main) -> Problem | None.  A Problem has
  name, stmt, lead (leading text kept verbatim), family, key (LP model identity), dropped (relaxed hypotheses),
  cases (sorted ints, exact enumeration, count-checked), case_rows(c) (row set of the case variable, for the cut),
  case_txt(c), branches (list; a case is closed when it is closed in every branch), branch_txt(bi),
  init_closed(bi) (cases a branch cannot hold), K(bi, G) (closed iff certified value > K), groups(bi, open),
  root(bi, cases, cdir) (optional: cert closing the whole branch, or None), solve(bi, G) -> dict(lb, cert, exact,
  rounds, sec), check(bi, G, cert) -> certified value (exact re-check), credit(bi, cert) -> branches the cert also
  closes, sweep(bi, cert, cases) -> other cases the same cert closes (re-checked), children(chain) / glue(chain, hc)
  (the cut), model_json() (written to census/model.json).
Engine: per-group census (groups first, bisect on failure, singles), resumable certificate cache
census/certs/<bi>_<gk>.npz + certs.tsv (pbr: byte-compatible with coverx_cut), sibling import (same key), load-aware
pool (<= min(CX_J, 10 - load) LP processes), LOW / budget verdicts, <= 4-child row-chain cut, split files + compile.
"""
import glob, hashlib, json, os, re, shutil, subprocess, sys, time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OG = os.environ.get('PNP_WORK', os.path.abspath('pnp_work'))
KBROOT = os.environ.get('CC_KB', OG + '/work/kb')
LEANCQ = os.environ.get('LEAN_CHECK') or next((p for p in (os.path.join(HERE, 'lib', 'lean_check.sh'), os.path.join(HERE, 'lean_check.sh')) if os.path.exists(p)), 'lean_check.sh')
MARGIN = float(os.environ.get('CX_MARGIN', 0.05))
TOL = 1e-6
LOGF = [None]


class NotShape(Exception):
    pass


def log(*a):
    s = time.strftime('%H:%M:%S ') + ' '.join(str(x) for x in a)
    if LOGF[0]:
        with open(LOGF[0], 'a') as f:
            f.write(s + '\n')
    print(s, file=sys.stderr, flush=True)


# ------------------------------------------------------------ statement text helpers (generic adapters) -------------
def read_main(path):
    t = open(path).read()
    m = re.search(r'theorem\s+(\S+)\s*:\s*', t)
    k = t.rfind(':= by')
    if not m or k < 0:
        return None, None
    return m.group(1), t[m.end():k].rstrip()


def top_lets(lead):
    """names of the top-level lets of the leading text (both '; '-separated one-liners and one-let-per-line layouts;
    a let whose value starts on the next line with col-0 lets holds those lets until its first col-0 non-let line)"""
    names = []
    if '\n' not in lead.strip():
        depth, cur, parts = 0, '', []
        for ch in lead:
            depth += ch in '([{⟨' and 1 or (ch in ')]}⟩' and -1 or 0)
            cur += ch
            if ch == ';' and depth == 0:
                parts.append(cur); cur = ''
        for p in parts + [cur]:
            m = re.match(r'\s*let\s+(\w+)', p)
            if m:
                names.append(m.group(1))
        return names
    nested = False
    for ln in lead.split('\n'):
        if not ln or ln[0] == ' ':
            continue
        m = re.match(r'let\s+(\w+)', ln)
        if nested:
            if m:
                continue
            nested = False
            continue
        if m:
            names.append(m.group(1))
            if ln.rstrip().endswith(':='):
                nested = True
    return names


def binder_split(stmt, rx):
    """(lead, binder, rest): rx matches the case binder (e.g. r'∀ H:D,'); lead = text before it (verbatim)"""
    m = re.search(rx, stmt)
    if not m:
        return None
    return stmt[:m.start()], m.group(0), stmt[m.end():]


def row_conds(var, chain, fmt='(({r} : Fin 25) {op} {v})'):
    """by-cases chain over rows: child k = r1..r(k-1) ∉ var, rk ∈ var; last child = all ∉"""
    out = []
    for k in range(len(chain) + 1):
        cs = [fmt.format(r=r, op='∉', v=var) for r in chain[:k]]
        if k < len(chain):
            cs.append(fmt.format(r=chain[k], op='∈', v=var))
        out.append(' ∧ '.join(cs))
    return out


def forall_glue(lets, var, chain, hc, nhyp=None):
    """Lean glue for '∀ var:T, (cond_k) → rest' children: intro, by_cases chain, exact hCk var ⟨ecx…⟩"""
    body = [f'  intro {" ".join(hc)}' + (' ' + ' '.join(lets) if lets else ''), f'  intro {var}',
            f'  by_cases ecx0 : ({chain[0]} : Fin 25) ∈ {var}']
    ind = '  '
    for k in range(len(chain)):
        prev = [f'ecx{i}' for i in range(k + 1)]
        arg = '⟨' + ', '.join(prev) + '⟩' if k else 'ecx0'
        body.append(f'{ind}· exact {hc[k]} {var} {arg}')
        if k + 1 < len(chain):
            body.append(f'{ind}· by_cases ecx{k + 1} : ({chain[k + 1]} : Fin 25) ∈ {var}')
            ind += '  '
        else:
            arg = '⟨' + ', '.join(prev) + '⟩' if len(prev) > 1 else prev[0]
            body.append(f'{ind}· exact {hc[k + 1]} {var} {arg}')
    return body


# ------------------------------------------------------------ census ------------------------------------------------
class Census:
    def __init__(self, pb, cdir):
        self.pb, self.cdir = pb, cdir
        self.key = pb.key
        os.makedirs(cdir + '/certs', exist_ok=True)
        self.opts = list(pb.cases)
        self.nb = len(pb.branches)
        self.closed = [set(pb.init_closed(bi)) for bi in range(self.nb)]
        self.low = {}
        mj = cdir + '/model.json'
        old = None
        try:
            old = json.load(open(mj)) if os.path.exists(mj) else None
        except ValueError:
            pass
        if old and old.get('key') != self.key:
            log(f'census model changed ({old.get("key")} -> {self.key}): old certificates moved to certs.old-{old.get("key")}')
            os.rename(cdir + '/certs', cdir + f'/certs.old-{old.get("key")}'); os.makedirs(cdir + '/certs')
        json.dump(pb.model_json(), open(mj, 'w'))
        self.import_siblings()
        for f in sorted(glob.glob(cdir + '/certs/*.npz')):
            self.add_cert_file(f)

    def import_siblings(self):
        n = 0
        for mj in glob.glob(f'{KBROOT}/{self.pb.family}/*/census/model.json'):
            d = os.path.dirname(mj)
            if os.path.abspath(d) == os.path.abspath(self.cdir):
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
        fi = int(z['fi'])
        G = [int(k) for k in z['G']]
        if fi >= self.nb or float(z['lb']) <= self.pb.K(fi, G) + TOL:
            return
        cert = {k: z[k] for k in z.files if k not in ('fi', 'G', 'lb', 'exact')}
        self.credit_closed(fi, G, cert)
        sw = z['sweep'] if 'sweep' in z.files else []
        if len(sw):
            self.closed[fi].update(int(k) for k in sw)

    def credit_closed(self, fi, G, cert):
        for bj in self.pb.credit(fi, cert):
            self.closed[bj].update(G)

    def save(self, fi, G, r, sweep=()):
        G = sorted(int(k) for k in G)
        gk = hashlib.sha1(json.dumps(G).encode()).hexdigest()[:12]
        fn = f'{self.cdir}/certs/{fi}_{gk}.npz'
        extra = {'sweep': np.array(sorted(sweep), dtype=np.int64)} if len(sweep) else {}
        np.savez_compressed(fn, fi=fi, G=np.array(G), lb=r['lb'], exact=-1.0 if r['exact'] is None else r['exact'],
                            **r['cert'], **extra)
        with open(self.cdir + '/certs.tsv', 'a') as fh:
            fh.write(f'{fi}\t{gk}\t{len(G)}\t{r["lb"]:.4f}\t{r["exact"]}\t{r["sec"]:.1f}\t{os.path.basename(fn)}\n')
        self.credit_closed(fi, G, r['cert'])
        self.closed[fi].update(sweep)

    def open_opts(self, fi):
        return [o for o in self.opts if o not in self.closed[fi]]

    def status(self):
        done = sum(1 for o in self.opts if all(o in c for c in self.closed))
        return done, len(self.opts)


_W = {}


def _work(args):
    fi, G, rounds = args
    r = _W['pb'].solve(fi, G, rounds=rounds)
    return fi, G, r


def _root(args):
    fi, G = args
    return fi, _W['pb'].root(fi, G, _W['cdir'])


def j_procs(Jarg=None):
    J = int(os.environ.get('CX_J', 5))
    if Jarg:
        J = min(J, Jarg)
    try:
        la = os.getloadavg()[0]
    except OSError:
        la = 0
    return max(1, min(J, int(10 - la))), la


def run_census(cen, budget, J):
    import multiprocessing as mp
    t_start = time.time()
    pb = cen.pb
    live = [fi for fi in range(cen.nb) if cen.open_opts(fi)]
    if not live:
        return 'done'
    _W['pb'], _W['cdir'] = pb, cen.cdir
    ctx = mp.get_context('fork')
    need = [fi for fi in live if pb.needs_root(fi, cen.cdir)]
    if need:
        log(f'root LPs for branches {need} ({min(J, len(need))} processes)')
        with ctx.Pool(min(J, len(need))) as pool:
            for fi, r in pool.imap_unordered(_root, [(fi, pb.branch_cases(fi)) for fi in need]):
                pb.root_done(fi, r, cen.cdir)
                if r.get('lb', -1) > pb.K(fi, pb.branch_cases(fi)) + TOL:
                    cen.save(fi, pb.branch_cases(fi), r)
                    log(f'branch {fi}: root LB {r["lb"]:.4f} > K: every case of this branch closed by the root')
                log(f'branch {fi} ({pb.branch_txt(fi)}): root {r.get("exact") if r.get("exact") is not None else "~%.4f" % r.get("lb", -1)} '
                    f'({r.get("rounds")} rounds, {r.get("sec", 0):.0f} s) {r.get("note", "")}')
    for fi in [f for f in live if f not in need]:   # cached roots (pbr: tight active sets from census/root_*.npz)
        pb.root_done(fi, None, cen.cdir)
    todo = []
    for fi in range(cen.nb):
        if cen.open_opts(fi):
            todo += [(fi, G) for G in pb.groups(fi, cen.open_opts(fi))]
    if not todo:
        return 'done'
    log(f'census: {len(todo)} groups, {J} processes, budget {budget:.0f} s')
    Jmax = J if os.environ.get('CX_FIXEDJ') else max(J, int(os.environ.get('CX_J', 5)))
    pool = ctx.Pool(Jmax)
    jcur, jt = J, time.time()
    pend, low, nlp, seq = {}, None, 0, [0]

    def submit(fi, G, rounds=25):
        seq[0] += 1
        pend[seq[0]] = pool.apply_async(_work, ((fi, G, rounds),))

    q = list(todo)
    try:
        while (q or pend) and low is None:
            if time.time() - jt > 60:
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
                    log(f'  {nlp} LPs, {d}/{n} cases closed, {time.time() - t_start:.0f} s')
                if r['lb'] > pb.K(fi, G) + TOL:
                    sw = pb.sweep(fi, r['cert'], [o for o in cen.open_opts(fi) if o not in G])
                    cen.save(fi, G, r, sw)
                elif len(G) > 1:
                    h = len(G) // 2
                    q[:0] = [(fi, G[:h]), (fi, G[h:])]
                elif r['exact'] is not None:
                    low = (fi, G[0], r['exact'])
                elif r['rounds'] < 60:
                    submit(fi, G, 80)
                else:
                    cen.low[(fi, G[0])] = r['lb']
                    log(f'case {pb.case_txt(G[0])} branch {fi}: LP not converged, LB {r["lb"]:.4f}')
            if time.time() - t_start > budget and not pend:
                break
    finally:
        pool.terminate(); pool.join()
    if low:
        cen.low[(low[0], low[1])] = low[2]
        return 'low', low
    return 'done' if cen.status()[0] == cen.status()[1] else 'budget'


# ------------------------------------------------------------ cut ---------------------------------------------------
def choose_rows(pb, F):
    """by-cases chain r1, r2, … (len F-1) over the case variable's rows minimising the largest child (all non-empty)"""
    rows = [set(pb.case_rows(o)) for o in pb.cases]
    n = len(rows)
    cand = [r for r in range(25) if 0 < sum(r in s for s in rows) < n]
    best = None

    def rec(chain, rest):
        nonlocal best
        if len(chain) == F - 1 or not rest:
            if not chain:
                return
            sizes, left = [], list(range(n))
            for r in chain:
                sizes.append(sum(1 for i in left if r in rows[i])); left = [i for i in left if r not in rows[i]]
            sizes.append(len(left))
            if min(sizes) == 0:
                return
            key = (max(sizes), -len(sizes))
            if best is None or key < best[0]:
                best = (key, list(chain), sizes)
            return
        for r in cand:
            if r in chain:
                continue
            k = sum(1 for i in rest if r in rows[i])
            if 0 < k < len(rest):
                rec(chain + [r], [i for i in rest if r not in rows[i]])
    rec([], list(range(n)))
    return best


def find_rules(main, tid):
    sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
    import taskrules as cd_auto  # depth / char limit / fan-out from the task folder
    depth, lim = cd_auto.find_rules(main, tid)
    return depth, lim, cd_auto.find_fanout(main, tid)


def find_name(main, tid, pb):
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
    return pb.name.replace('OG.S', 'OG.Split.S', 1), None


def leancq(path):
    r = subprocess.run([LEANCQ, path], capture_output=True, text=True)
    lg = path[:-5] + '.compile.log'
    txt = open(lg, errors='replace').read() if os.path.exists(lg) else r.stdout + r.stderr
    ax = re.search(r"depends on axioms: \[([^\]]*)\]", txt)
    errs = [l for l in txt.splitlines() if ': error' in l]
    ut = re.search(r'User time \(seconds\): ([\d.]+)', txt)
    return r.returncode, errs, (ax.group(1) if ax else None), (float(ut.group(1)) if ut else None)


def split_lean(name, children, stmt, body):
    return ('import Mathlib\n\n' + f'theorem {name} : ' + ''.join(f'({c}) → ' for c in children)
            + f'({stmt}) := by\n' + '\n'.join(body) + '\n')


def write_split(main, tid, pb, cen, out, adapter, compile_=True):
    sd = os.path.join(out, 'split')
    if os.path.isdir(sd):
        shutil.rmtree(sd)
    os.makedirs(sd)
    depth, lim, fan = find_rules(main, tid)
    if depth is not None and depth >= 8:   # hub over-depth cap allows children at depth 8 (fb4066494599, 2026-12-20)
        return None, f'parent depth {depth} >= 8: no further cut'
    F = min(4, fan)
    ch = choose_rows(pb, F)
    if ch is None:
        return None, 'no row chain splits the cases into >= 2 non-empty children'
    _, chain, sizes = ch
    children = pb.children(chain)
    bad = []
    if len(set(children)) != len(children) or pb.stmt in children:
        bad.append('children not distinct')
    for k, c in enumerate(children, 1):
        if re.search(r'\bmatch\b|\bby\b|--|/-|"|«|\bsorry\b', c[len(pb.lead):]):
            bad.append(f'child {k}: forbidden token')
        if not c.startswith(pb.lead):
            bad.append(f'child {k}: leading text not kept verbatim')
        if len(c) - len(pb.lead) > lim:
            bad.append(f'child {k}: {len(c) - len(pb.lead)} chars outside the leading text > {lim}')
    if bad:
        return None, '; '.join(bad)
    name, tmpl = find_name(main, tid, pb)
    hc = [f'hC{k}' for k in range(1, len(children) + 1)]
    lean = split_lean(name, children, pb.stmt, pb.glue(chain, hc))
    if len(lean.encode()) > 1 << 20:
        return None, f'Split.lean {len(lean.encode())} bytes > 1 MiB'
    open(sd + '/Split.lean', 'w').write(lean)
    open(sd + '/SplitAx.lean', 'w').write(lean + f'\n#print axioms {name}\n')
    open(sd + '/kids.lean', 'w').write('import Mathlib\n\n' + ''.join(
        f'theorem CCKid{k} : ({c}) := by\n  sorry\n\n' for k, c in enumerate(children, 1)))
    for k, c in enumerate(children, 1):
        os.makedirs(f'{sd}/child{k}', exist_ok=True)
        open(f'{sd}/child{k}/Main.lean', 'w').write(f'import Mathlib\n\ntheorem {pb.name}_c{k} : {c} := by\n  sorry\n')
    shutil.copy(main, sd + '/parent.lean')
    json.dump({'og_split': 1, 'children': children, 'lean': lean}, open(sd + '/split.json', 'w'), ensure_ascii=False)
    json.dump({'adapter': adapter, 'chain': chain, 'sizes': sizes, 'census': cen.cdir, 'key': cen.key, 'id': tid,
               **pb.cut_extra()}, open(sd + '/cut.json', 'w'))
    evp = sd + '/ev.py'
    open(evp, 'w').write(
        '# casecensus evidence check (exit 0 only on complete evidence): re-parses parent.lean with the adapter,\n'
        '# re-enumerates the cases, rebuilds the children and re-checks every stored certificate exactly.\n'
        'import subprocess, sys\n'
        f'sys.exit(subprocess.call(["python3", "-I", "{HERE}/cc_ev.py", "{sd}"]))\n')
    plan = [f'casecensus ({adapter}) certified cut of {tid} ({pb.name}): {pb.case_desc()}, {len(cen.opts)} cases x '
            f'{cen.nb} branches, all closed',
            f'theorem {name} (template {tmpl or "none: from the statement name"}); parent depth {depth}; '
            f'char limit {lim}; fan-out limit {fan}',
            f'dropped hypotheses (relaxed; children keep them): {pb.dropped or "none"}']
    for k, s in enumerate(sizes, 1):
        plan.append(f'  child {k}: {s} cases; {len(children[k - 1]) - len(pb.lead)} chars outside the leading text')
    res = {'children': len(children), 'sizes': sizes, 'chain': chain, 'bytes': len(lean.encode())}
    if compile_:
        t = time.time()
        rc, errs, ax, ut = leancq(sd + '/SplitAx.lean')
        okax = ax is not None and set(a.strip() for a in ax.split(',') if a.strip()) <= {'propext', 'Classical.choice', 'Quot.sound'}
        plan.append(f'SplitAx.lean: rc {rc}, {len(errs)} errors, axioms [{ax}], user {ut} s, wall {time.time() - t:.0f} s')
        rk, ek, _, uk = leancq(sd + '/kids.lean')
        kerr = [e for e in ek if 'declaration uses' not in e]
        plan.append(f'kids.lean (children elaborate alone, sorry): rc {rk}, {len(kerr)} errors, user {uk} s')
        res.update(compile_rc=rc, axioms=ax, user=ut, kids_rc=rk, kids_user=uk)
        if rc != 0 or errs or not okax or kerr:
            open(sd + '/plan.txt', 'w').write('\n'.join(plan) + '\n')
            return None, f'compile failed (SplitAx rc {rc}, {errs[:1]}, axioms {ax}; kids {kerr[:1]})'
    t = time.time()
    ev = subprocess.run(['python3', '-I', evp], capture_output=True, text=True)
    plan.append('ev.py: ' + (ev.stdout.strip().splitlines() or ['?'])[-1] + f' (exit {ev.returncode}, {time.time() - t:.0f} s)')
    open(sd + '/plan.txt', 'w').write('\n'.join(plan) + '\n')
    res['ev_rc'] = ev.returncode
    if ev.returncode != 0:
        return None, 'ev.py failed: ' + (ev.stdout + ev.stderr).strip()[-300:]
    return res, None


def home_agent(main, tid=None):
    m = re.search(r'/agents/(w\d+)/', os.path.abspath(main))
    if m:
        return m.group(1)
    for d in sorted(glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/agents/w*/tasks/pnp/{tid}*') if tid else []):
        return re.search(r'/agents/(w\d+)/', d).group(1)
    return os.environ.get('HOME_AGENT', 'w6')


def register(row, tid, tag='casecensus'):
    path = OG + '/work/retake/splits.tsv'
    lines = open(path).read().splitlines(True)
    if any(l.startswith(tid + '\t') for l in lines):
        log(f'{tid} already in splits.tsv: not registered again')
        return False
    bak = path + f'.bak-2026-12-20-{tag}'
    if not os.path.exists(bak):
        shutil.copy(path, bak)
    with open(path + '.tmp', 'w') as f:
        f.writelines(lines + ([row] if row.endswith('\n') else [row + '\n']))
    os.replace(path + '.tmp', path)
    return True

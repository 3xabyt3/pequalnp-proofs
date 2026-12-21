"""pipeline.py - CSP2 instance -> CNF -> CaDiCaL LRAT -> reduced CNF -> tools/rup/emit.py -> Lean file with the
CubeLib certificate (python3 -I).  Used by gen.py.

run(c, work, name, glue, main, nf, ...) -> (status, info)
  status 'proof' (Lean file written), 'sat' (model found: counterexample to the CSP), 'big' (proof too large),
  'timeout' (solver budget exceeded).
"""
import os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
RUP = os.path.join(os.path.dirname(HERE), 'rup')
sys.path.insert(0, RUP)
import emit  # noqa: E402  (tools/rup/emit.py: read_cnf, read_lrat, build_tree-compatible layout)
from csp2 import zzenc  # noqa: E402

MAX_HLITS = 7_500_000


def pack(digits, w):
    x = 0
    for d in reversed(digits):
        assert 1 <= d < (1 << w), d
        x = (x << w) | d
    return x


def tree(nodes):
    """Braun tree of (a, b, c) Nat triples, same layout as RupLib.get"""
    sys.setrecursionlimit(1000000)

    def bt(idxs):
        if not idxs:
            return "Tr.lf"
        a, b, c = nodes[idxs[0]]
        return "(Tr.nd %s %d %d %d %s)" % (bt(idxs[1::2]), a, b, c, bt(idxs[2::2]))
    return bt(list(range(len(nodes))))


def cadical(cnf, lrat, timeout):
    t0 = time.time()
    try:
        r = subprocess.run(['cadical', '-q', '--lrat=true', '--no-binary', cnf, lrat],
                           stdout=subprocess.DEVNULL, timeout=timeout)
    except subprocess.TimeoutExpired:
        return 'timeout', time.time() - t0
    return {10: 'sat', 20: 'unsat'}.get(r.returncode, 'err%d' % r.returncode), time.time() - t0


def used_originals(cnf, lrat):
    nv, cls = emit.read_cnf(cnf)
    k0 = len(cls)
    adds, order = emit.read_lrat(lrat, k0)
    root = [cid for cid in order if not adds[cid][0]][0]
    keep, stack = set(), [root]
    while stack:
        x = stack.pop()
        if x in keep or x <= k0:
            continue
        keep.add(x)
        stack.extend(adds[x][1])
    return cls, sorted({h for cid in keep for h in adds[cid][1] if h <= k0})


def run(c, work, name, glue, main, nf, timeout=600, piece=50, max_hlits=MAX_HLITS, log=print, stats_only=False):
    os.makedirs(work, exist_ok=True)
    c.cnf()
    cnf1 = os.path.join(work, name + '.cnf')
    c.dimacs(cnf1)
    tags = [t for _, _, t in c.clauses]
    log(f'csp: {len(c.dom)} groups, {len(c.cons)} constraints, {c.nv} vars, {len(c.clauses)} clauses')
    st, dt = cadical(cnf1, cnf1 + '.lrat', timeout)
    log(f'cadical: {st} {dt:.1f} s')
    if st != 'unsat':
        return st, {'time': dt}
    cls, used = used_originals(cnf1, cnf1 + '.lrat')
    os.remove(cnf1 + '.lrat')
    # reduced CNF: used clauses in original order, variables renamed by first use
    # variables renamed in original (group-major, domain) order: a one-hot ALO clause becomes the
    # consecutive atoms of its group, checked by CubeLib's fast path
    usedv = sorted({abs(x) for h in used for x in cls[h - 1]})
    ren = {v: i + 1 for i, v in enumerate(usedv)}
    rcls, rtags = [], []
    for h in used:
        cl = cls[h - 1]
        rcls.append([ren[x] if x > 0 else -ren[-x] for x in cl])
        rtags.append(tags[h - 1])
    cnf2 = os.path.join(work, name + '.r.cnf')
    with open(cnf2, 'w') as f:
        f.write(f'p cnf {len(ren)} {len(rcls)}\n')
        for cl in rcls:
            f.write(' '.join(map(str, cl)) + ' 0\n')
    st, dt2 = cadical(cnf2, cnf2 + '.lrat', timeout)
    log(f'reduced: {len(ren)} vars, {len(rcls)} clauses; cadical {st} {dt2:.1f} s')
    if st != 'unsat':
        return 'err-reduced', {}
    core = os.path.join(work, name + '.core.lean')
    out = subprocess.run([sys.executable, '-I', os.path.join(RUP, 'emit.py'), cnf2, cnf2 + '.lrat', core,
                          '--stats-only'], capture_output=True, text=True)
    stats = out.stdout.strip().split('\t')
    hl = int(stats[6])
    log('emit stats: ' + out.stdout.strip())
    if hl > max_hlits:
        return 'big', {'hint_lits': hl, 'time': dt}
    if stats_only:
        return 'fits', {'hint_lits': hl, 'time': dt, 'stats': stats}
    out = subprocess.run([sys.executable, '-I', os.path.join(RUP, 'emit.py'), cnf2, cnf2 + '.lrat', core],
                         capture_output=True, text=True)
    if out.returncode:
        return 'err-emit', {'msg': out.stderr[-500:]}
    os.remove(cnf2 + '.lrat')
    # --- CubeLib data ---
    inv = {v: k for k, v in ren.items()}
    vt = [(0, 0, 0)] + [(g, zzenc(val), 0) for g, val in (c.atom(inv[v]) for v in range(1, len(ren) + 1))]
    # digit width
    digs = []
    for g in range(len(c.dom)):
        digs += [zzenc(v) + 1 for v in c.dom[g]] + [zzenc(x) + 1 for t in c.terms[g] for x in t]
        digs += [zzenc(c.const[g]) + 1, zzenc(c.q[g]) + 1, zzenc(c.defk[g]) + 1]
    for k in range(1, len(c.cons)):
        kind, fact, pc, sc, ps = c.cons[k]
        digs += [g + 1 for g in sc] + [zzenc(v) + 1 for v in ps] + [zzenc(kind) + 1, zzenc(fact) + 1, zzenc(pc) + 1]
    w = max(digs).bit_length()
    fuel = 1 + max([len(d) for d in c.dom] + [2 * len(t) for t in c.terms] +
                   [max(len(cc[3]), len(cc[4])) for cc in c.cons[1:]] + [3])
    gt = []
    for g in range(len(c.dom)):
        gt.append((pack([zzenc(v) + 1 for v in c.dom[g]], w),
                   pack([zzenc(x) + 1 for t in c.terms[g] for x in t], w),
                   pack([zzenc(c.const[g]) + 1, zzenc(c.q[g]) + 1, zzenc(c.defk[g]) + 1], w)))
    dummy = c.dummy_fact
    ct = [(0, pack([zzenc(0) + 1, zzenc(0) + 1], w), pack([zzenc(1) + 1, zzenc(dummy) + 1, zzenc(3) + 1], w))]
    for k in range(1, len(c.cons)):
        kind, fact, pc, sc, ps = c.cons[k]
        ct.append((pack([g + 1 for g in sc], w), pack([zzenc(v) + 1 for v in ps], w),
                   pack([zzenc(kind) + 1, zzenc(fact) + 1, zzenc(pc) + 1], w)))
    at = [(t, 0, 0) for t in rtags]
    NG, NC, K0 = len(c.dom), len(c.cons), len(rcls)
    core_text = open(core).read()
    # arguments of `check` from the emitted file: "theorem chk : check T B F B2 Fh k0 n e = true"
    line = [l for l in core_text.splitlines() if l.startswith('theorem chk : check T ')][0]
    args = line.split('check T ')[1].split(' = true')[0].split()
    B, Fv = args[0], args[1]
    lib = open(os.path.join(HERE, 'CubeLib.lean')).read()
    assert core_text.startswith('import Mathlib\n')
    core_text = core_text.replace('import Mathlib\n', 'import Mathlib\n\nset_option Elab.async false\n', 1)
    L = [core_text, '\n', lib, '\n', glue, '\nnamespace Rup\n\nnoncomputable section\n\n']
    L.append('set_option maxHeartbeats 100000000 in\ndef VT : Tr :=\n  ' + tree(vt) + '\n\n')
    L.append('set_option maxHeartbeats 100000000 in\ndef GT : Tr :=\n  ' + tree(gt) + '\n\n')
    L.append('set_option maxHeartbeats 100000000 in\ndef CT : Tr :=\n  ' + tree(ct) + '\n\n')
    L.append('set_option maxHeartbeats 100000000 in\ndef AT : Tr :=\n  ' + tree(at) + '\n\n')
    L.append(f'def SS : CS := ⟨VT, GT, CT, AT, {1 << w}, {fuel}, {NG}, {NC}⟩\n\nend\n\n')

    def pieces(tot, p, start=0):
        out, i = [], start
        while i < tot:
            out.append((i, min(p, tot - i))); i += p
        return out

    def ranged(nm, fn, tot, p, start=0):
        ps = pieces(tot, p, start)
        for q, (s0, ln) in enumerate(ps):
            L.append(f'theorem {nm}_{q} : rangeOK ({fn}) {s0} {ln} = true := by decide +kernel\n\n')
        last = len(ps) - 1
        L.append(f'theorem {nm}_g{last} : rangeOK ({fn}) {ps[last][0]} {ps[last][1]} = true := {nm}_{last}\n\n')
        for q in range(last - 1, -1, -1):
            s0, ln = ps[q]
            rest = tot - ps[q + 1][0]
            L.append(f'theorem {nm}_g{q} : rangeOK ({fn}) {s0} {ln + rest} = true :=\n'
                     f'  rangeOK_join _ {ln} {rest} {ln + rest} {s0} {s0 + ln} rfl rfl {nm}_{q} {nm}_g{q + 1}\n\n')
        L.append(f'theorem {nm} : ∀ i < {tot}, ({fn}) i = true := fun i hi =>\n'
                 f'  rangeOK_sound _ {tot} 0 {nm}_g0 i (Nat.zero_le _) (by omega)\n\n')
    ranged('hok', f'fun i => SS.clauseOK (cl T {B} {Fv} i) (SS.tag i)', K0, piece)
    ranged('hdm', 'fun g => SS.domOK g', NG, piece)
    ranged('hcn', f'fun k => SS.conOK fqFactU {nf} k', NC, piece)
    L.append('end Rup\n\n')
    L.append(main.replace('@CHK@', f'T {" ".join(args)}').replace('@NF@', str(nf)))
    outp = os.path.join(work, name + '.lean')
    with open(outp, 'w') as f:
        f.write(''.join(L))
    return 'proof', {'hint_lits': hl, 'time': dt, 'file': outp, 'bytes': os.path.getsize(outp),
                     'K0': K0, 'NG': NG, 'NC': NC}

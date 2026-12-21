#!/usr/bin/env python3
"""screenwit: exact small-integer SAT witness finder for screen-layout units (see README.md).

  screenwit.py parse  SRC                      # spec JSON (what the encoder sees)
  screenwit.py find   SRC [opts] [--out DIR] [--compile]
  screenwit.py gate   SRC [opts]               # child-truth gate for 'words <= L' cuts
  screenwit.py gatesplit split_<id>[/split.json] [opts]   # gate every child of a cutgen split (SRC 'split.json#k' = child k)
  screenwit.py lns    SRC START [opts]         # exact LNS from an annealer point (search3g output with PARAMS, or witness json)
  screenwit.py check  SRC WITNESS.json         # exact bounded check + all-lengths rejection closure
  screenwit.py lean   SRC WITNESS.json OUT.lean
SRC: a .lean file (theorem/example), pack.json, og-show output, a raw statement, or id:<hex prefix> (cached packs).
opts: --bits B (entry box [-2^(B-1), 2^(B-1)-1], default 2)  --sbits B (P/Q/C box)  --hbits B
      --W W (score modulus 2^W, default 12)  --core L (length cap for unbounded statements, default 3)
      --timeout S (default 600)  --cores K (cube split over K processes, max 3; default 1)
      --Wacc W' (clean-score modulus, default max(W,12))  --primes 3,5  --vals lo,hi  --nogauge  --init L  --ladder
      --name THEOREM (refutation theorem name; default the statement's)  --compile (lean_compile.sh + #print axioms)
exit codes (find): 0 FOUND, 3 UNSAT in box, 2 timeout/unsupported; (gate) 0 PASS, 1 FALSE CHILD, 2 UNDECIDED
"""
import sys, os, json, glob, time, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import parse, model, solve, leangen

LEANC = os.environ.get('LEAN_COMPILE', os.path.join(HERE, 'lib', 'lean_compile.sh'))
SCREEN99 = os.environ.get('SCREEN99', os.path.join(HERE, '..', 'screen99', 'search.py'))

def resolve(src):
    if '#' in src and (src.split('#')[0].endswith('split.json') or os.path.isdir(src.split('#')[0])):
        p, k = src.split('#'); p = os.path.join(p, 'split.json') if os.path.isdir(p) else p
        return json.load(open(p))['children'][int(k)], src
    if src.startswith('id:'):
        pre = src[3:]
        pats = [f'{os.environ.get("OG_HOME", "/nonexistent")}/agents/*/tasks/pnp/{pre}*/Main.lean', f'split_{pre}*/task.lean',
                f'work/**/{pre}*/Main.lean']
        for p in pats:
            hits = sorted(glob.glob(p, recursive=True))
            if hits: return open(hits[0]).read(), hits[0]
        raise SystemExit(f'no cached statement for {pre}')
    return open(src).read(), src

def opts(argv):
    o = dict(Wacc=12, init=1, gauge=True, vlo=None, vhi=None, primes=(), bits=2, sbits=None, hbits=None, W=12, core=3, timeout=600, out=None, compile=False, cores=1, name=None)
    i = 0; rest = []
    while i < len(argv):
        a = argv[i]
        if a in ('--bits', '--sbits', '--hbits', '--W', '--core', '--timeout', '--cores', '--init', '--Wacc'):
            o[a[2:]] = int(argv[i + 1]); i += 2
        elif a in ('--out', '--name'): o[a[2:]] = argv[i + 1]; i += 2
        elif a == '--vals': o['vlo'], o['vhi'] = (int(t) for t in argv[i + 1].split(',')); i += 2
        elif a == '--primes': o['primes'] = tuple(int(t) for t in argv[i + 1].split(',') if t); i += 2
        elif a == '--compile': o['compile'] = True; i += 1
        elif a == '--nogauge': o['gauge'] = False; i += 1
        elif a == '--ladder': o['ladder'] = True; i += 1
        else: rest.append(a); i += 1
    o['cores'] = max(1, min(3, o['cores']))
    return o, rest

def box_desc(spec, o):
    b = o['bits']; sb = o['sbits'] or b; hb = o['hbits'] or b
    lo = lambda n: -(1 << (n - 1)); hi = lambda n: (1 << (n - 1)) - 1
    rej, acc = model.core_limits(spec, o['core'])
    if o.get('vlo') is not None: return (f"entries [{o['vlo']},{o['vhi']}] (all params), x/y gauge-fixed, words<= {max(rej, acc)} (rej<= {rej}, acc<= {acc}), clean scores != 0 mod " + '*'.join(([f"2^{max(o['W'], o.get('Wacc', 12))}"] if o['W'] else []) + [str(p) for p in o['primes']]))
    g = 'x/y gauge-fixed' if o.get('gauge', True) else 'x/y free in the box'
    return (f"entries [{lo(b)},{hi(b)}] (h [{lo(hb)},{hi(hb)}], scores [{lo(sb)},{hi(sb)}]), {g}, "
            f"words<= {max(rej, acc)} (rej<= {rej}, acc<= {acc}), clean scores != 0 mod " + '*'.join(([f"2^{max(o['W'], o.get('Wacc', 12))}"] if o['W'] else []) + [str(p) for p in o['primes']]))

def screen99_check(spec, W, maxl):
    """cross-check with tools/screen99/search.py --check when the statement is in its family
    (Bool-p rank-1 fits on both sides, two products, reversed right reader). Returns its last line or None."""
    if not (spec['score'] == 'p2' and spec['rev'] and all(spec['sides'][s]['fit'] == 'ps' for s in 'AB')): return None
    if 'P' not in W: W = model.c_to_pq(W)
    def side(S):
        return {'N': S['N'], 'u': S['u'], 'v': S['v'], 'a': [S['a'][c][0] for c in range(3)], 'b': [S['b'][c][0] for c in range(3)],
                'h': [S['h'][c][0] for c in range(3)]}
    pat = lambda s: ''.join('T' if t else 'F' for t in spec['sides'][s]['pb'])
    det = lambda s: spec['detpat'].get(s, 'FFF').replace('x', 'F')
    J = {'pA': pat('A'), 'sA': det('A'), 'pB': pat('B'), 'sB': det('B'), 'maxl': maxl, 'A': side(W['A']), 'B': side(W['B']),
         'x': W['x'], 'y': W['y'], 'P': W['P'], 'Q': W['Q']}
    import tempfile
    fd, p = tempfile.mkstemp(suffix='.json'); os.write(fd, json.dumps(J).encode()); os.close(fd)
    r = subprocess.run(['python3', '-I', SCREEN99, '--check', p], capture_output=True, text=True)
    os.unlink(p)
    return (r.stdout.strip().splitlines() or ['(no output)'])[-1]

def all_lengths_report(spec, W):
    try:
        return [model.closure_ok(spec, W, c) for c in range(3)]
    except Exception as e:
        return 'error %r' % e

def canon_key(spec):
    ex = sorted(str(tuple(e)) for e in spec['extras'] if e[0] != 'vec')
    ex = '[' + ', '.join(ex) + ']'
    wd = spec['words']; A = spec['sides']['A']; B = spec['sides']['B']
    return (f"A{A['r']}{A['p']}|B{B['r']}{B['p']}|{spec['score']}|rev={spec['rev']}|rej={wd['rej']}|acc={wd['acc']}|"
            f"l3nb={wd['l3nb']}|extras={ex}|det={dict(sorted(spec['detpat'].items()))}|minor={sorted(spec['minor'])}")

def known_lookup(spec):
    try: K = json.load(open(os.path.join(HERE, 'known.json')))
    except Exception: return None
    k = canon_key(spec)
    for row in K.get('false', []):
        if row['key'] == k: return row
    return None

def bounded_statement(spec):
    wd = spec['words']
    return wd['rej'] is not None and wd['acc'] is not None and max(wd['rej'], wd['acc']) <= 3

def cmd_find(argv, gate=False):
    o, rest = opts(argv)
    text, path = resolve(rest[0])
    spec = parse.parse_text(text)
    box = box_desc(spec, o)
    print(f'# {path}\n# layout A r={spec["sides"]["A"]["r"]} p={spec["sides"]["A"]["p"]} B r={spec["sides"]["B"]["r"]} p={spec["sides"]["B"]["p"]} '
          f'score={spec["score"]} rev={spec["rev"]} words={spec["words"]} extras={spec["extras"]} det={spec["detpat"]} minor={list(spec["minor"])}')
    print('# box: ' + box, flush=True)
    kn = known_lookup(spec)
    if kn:
        print(f"# KNOWN FALSE up to the x/y gauge: same canonical statement as {kn['id']} ({kn['why']})")
        if gate:
            print(f"GATE FALSE-CHILD: equivalent (GL(3,Z) gauge of x/y) to refuted {kn['id']}; do NOT cut"); return 1
    if o.get('ladder') and max(model.core_limits(spec, o['core'])) >= 3 and not gate:
        # ladder: solve the words <= 2 relaxation first (CEGAR + LNS polish), then exact LNS on the full statement
        sp2 = dict(spec, words=dict(spec['words'], rej=min(2, model.core_limits(spec, o['core'])[0]), acc=min(2, model.core_limits(spec, o['core'])[1])))
        t_l2 = 0.4 * o['timeout']
        print(f'# ladder: words <= 2 relaxation for {t_l2:.0f}s', flush=True)
        r2 = solve.search(sp2, bits=o['bits'], W=o['W'], core=o['core'], timeout=t_l2, sbits=o['sbits'], hbits=o['hbits'],
                          cores=o['cores'], primes=o['primes'], vlo=o['vlo'], vhi=o['vhi'], gauge=o['gauge'], init=o['init'],
                          log=lambda s_: print(s_, flush=True))
        print(f"# ladder L2: {r2['status']} in {r2['time']:.0f}s", flush=True)
        if r2['status'] == 'UNSAT':
            r = r2
        elif r2['status'] == 'FOUND':
            r = solve.lns(spec, r2['witness'], bits=max(3, o['bits']), W=o['W'], core=o['core'], timeout=o['timeout'] - r2['time'],
                          round_time=120, kmin=1, kmax=3, log=lambda s_: print(s_, flush=True))
            r['stats'] = dict(r['stats'], ladder_l2=round(r2['time']), lns_best=r['best_viol'])
            r['time'] += r2['time']
        else:
            r = r2
    else:
     r = solve.search(spec, bits=o['bits'], W=o['W'], core=o['core'], timeout=o['timeout'], sbits=o['sbits'], hbits=o['hbits'],
                     cores=o['cores'], primes=o['primes'], vlo=o['vlo'], vhi=o['vhi'], gauge=o['gauge'], init=o['init'], Wacc=o['Wacc'], log=lambda s: print(s, flush=True))
    st = r['status']
    print(f'RESULT {st} time={r["time"]:.1f}s stats={r["stats"]}')
    if st == 'FOUND':
        W = r['witness']
        al = all_lengths_report(spec, W)
        print('WITNESS ' + json.dumps(W))
        print(f'# exact bounded check: PASS; all-lengths rejection per colour: {al}')
        s99 = screen99_check(spec, W, max(model.core_limits(spec, o['core'])))
        if s99: print('# screen99 --check: ' + s99)
        if o['out']:
            os.makedirs(o['out'], exist_ok=True)
            json.dump(W, open(os.path.join(o['out'], 'witness.json'), 'w'))
            if bounded_statement(spec):
                lf = os.path.join(o['out'], 'Refute.lean')
                open(lf, 'w').write(leangen.generate(spec, W, o['name'] or spec.get('theorem')))
                print('# Lean refutation written: ' + lf)
                if o['compile']: compile_lean(lf)
            else:
                print('# statement is not length-bounded (<=3): witness covers the core only; no finite Lean refutation')
    if gate:
        if st == 'FOUND':
            print(f'GATE FALSE-CHILD: witness found in box ({box}); do NOT cut'); return 1
        if st == 'UNSAT' and r['stats'].get('structural'):
            print(f"GATE PASS (STRUCTURAL, box-free): {r['stats']['structural'][0]} -- with the gauge x/y = fixed 0/1 vector this is a real obstruction; check by hand")
            return 0
        if st == 'UNSAT':
            print(f'GATE PASS: no small witness found in box B ({box}). Not a proof.'); return 0
        print(f'GATE UNDECIDED: {st} after {r["time"]:.0f}s in box ({box})'); return 2
    return 0 if st == 'FOUND' else (3 if st == 'UNSAT' else 2)

def compile_lean(lf):
    lf = os.path.abspath(lf)
    t0 = time.time()
    chk = lf[:-5] + '_axioms.lean'
    src = open(lf).read()
    import re
    thm = re.search(r'theorem (\S+) :', src).group(1)
    open(lf, 'w').write(src + f'\n#print axioms {thm}\n')
    p = subprocess.run([LEANC, lf], capture_output=True, text=True)
    out = (p.stdout + p.stderr).strip()
    print(f'# compile rc={p.returncode} in {time.time() - t0:.0f}s')
    print('\n'.join('#   ' + l for l in out.splitlines()[-15:]))
    bad = [a for a in ('sorryAx', 'ofReduceBool', 'Lean.trustCompiler') if a in out]
    ok = p.returncode == 0 and 'error' not in out.lower() and not bad
    print('# LEAN ' + ('PASS (axioms: ' + out[out.find('depends on axioms'):].split(']')[0] + '])' if ok else 'FAIL'))
    return ok

def cmd_lns(argv):
    import conv
    o, rest = opts(argv)
    text, path = resolve(rest[0]); spec = parse.parse_text(text)
    st = open(rest[1]).read()
    W = conv.from_search3g(st, spec['score']) if 'PARAMS' in st else json.loads(st)
    # make the start meet coordinate conditions on x / y by a unimodular change of basis (exact, z unchanged)
    from enc import Encoder
    e0 = Encoder(spec, bits=2, W=1)
    for side, vx in (('A', 'x'), ('B', 'y')):
        tgt = e0.gauge_vec(vx)
        cons = [ex for ex in spec['extras'] if ex[0] == 'vec' and ex[1] == vx]
        if cons and any((W[vx][ex[2]] == 0) != (ex[3] == 'z') for ex in cons):
            from math import gcd
            g = 0
            for t in W[vx]: g = gcd(g, t)
            if g > 1: W[vx] = [t // g for t in W[vx]]
            G = conv.unimodular_to(W[vx], tgt)
            if G: W = conv.change_basis(W, side, G); print(f'# start: {vx} moved to {W[vx]} by a unimodular change of basis')
    print(f'# {path}: LNS from {rest[1]}', flush=True)
    r = solve.lns(spec, W, bits=max(3, o['bits']), W=o['W'], primes=o['primes'], core=o['core'], timeout=o['timeout'], round_time=120, kmin=1, kmax=3, par=o["cores"],
                  log=lambda s_: print(s_, flush=True))
    print(f"RESULT {r['status']} best={r['best_viol']} time={r['time']:.0f}s rounds={r['stats']['rounds']}")
    if o['out']:
        os.makedirs(o['out'], exist_ok=True); json.dump(r['best'], open(os.path.join(o['out'], 'lns_best.json'), 'w'))
    if r['status'] == 'FOUND':
        Wf = r['witness']
        print('WITNESS ' + json.dumps(Wf))
        print(f'# exact bounded check: PASS; all-lengths rejection per colour: {all_lengths_report(spec, Wf)}')
        if o['out'] and bounded_statement(spec):
            lf = os.path.join(o['out'], 'Refute.lean')
            open(lf, 'w').write(leangen.generate(spec, Wf, o['name'] or spec.get('theorem')))
            print('# Lean refutation written: ' + lf)
            if o['compile']: compile_lean(lf)
        return 0
    return 2

def cmd_check(argv):
    o, rest = opts(argv)
    text, path = resolve(rest[0]); spec = parse.parse_text(text)
    W = json.load(open(rest[1]))
    v = model.check(spec, W, o['core'])
    print(f'bounded violations: {len(v)} {v[:8]}')
    print(f'all-lengths rejection per colour: {all_lengths_report(spec, W)}')
    s99 = screen99_check(spec, W, max(model.core_limits(spec, o['core'])))
    if s99: print('screen99 --check: ' + s99)
    return 0 if not v else 1

def cmd_lean(argv):
    o, rest = opts(argv)
    text, path = resolve(rest[0]); spec = parse.parse_text(text)
    W = json.load(open(rest[1]))
    assert not model.check(spec, W, o['core']), 'witness fails the exact check'
    open(rest[2], 'w').write(leangen.generate(spec, W, o['name'] or spec.get('theorem')))
    print('written', rest[2])
    if o['compile']: return 0 if compile_lean(rest[2]) else 1
    return 0

def _term(signum, frame):
    print('RESULT TIMEOUT (killed by outer timeout)', flush=True)
    sys.exit(2)

def main():
    import signal
    signal.signal(signal.SIGTERM, _term)
    if len(sys.argv) < 3: print(__doc__); return 2
    c, argv = sys.argv[1], sys.argv[2:]
    if c == 'parse':
        text, path = resolve(argv[0]); sp = parse.parse_text(text); sp.pop('statement', None)
        print(json.dumps({k: v for k, v in sp.items() if k != 'conj'}, indent=1)); return 0
    if c == 'find': return cmd_find(argv)
    if c == 'gate': return cmd_find(argv, gate=True)
    if c == 'check': return cmd_check(argv)
    if c == 'lns': return cmd_lns(argv)
    if c == 'gatesplit':
        o, rest = opts(argv)
        p = rest[0]; p = os.path.join(p, 'split.json') if os.path.isdir(p) else p
        n = len(json.load(open(p))['children']); worst = 0
        for k in range(n):
            print(f'== child {k}', flush=True)
            rc = cmd_find([f'{p}#{k}'] + argv[1:], gate=True)
            worst = 1 if rc == 1 else max(worst, rc) if worst != 1 else 1
        print('GATESPLIT ' + {0: 'PASS (no small witness for any child)', 1: 'FALSE CHILD FOUND: do not hand in',
                              2: 'UNDECIDED (some child timed out)'}[worst])
        return worst
    if c == 'lean': return cmd_lean(argv)
    print(__doc__); return 2

if __name__ == '__main__':
    try:
        sys.exit(main())
    except parse.Unsupported as e:
        print(f'UNSUPPORTED statement shape: {e}')
        sys.exit(2)

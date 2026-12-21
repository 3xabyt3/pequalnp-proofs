#!/usr/bin/env python3
"""verify.py — pure re-check of integer certificate tables before any Lean compile (python3 -I).

  verify.py PROB.json DIR [--dfs] [--cases id1,id2,…]
  verify.py PROB.json --tables T0.json,T1.json,… [--dfs]

DIR = a round.py output (DIR/tables/<k>.json, DIR/assign.json; without assign.json every case may use any
table). Independent of round.py: block loads come from ag25.blocks() (the 360,905 closed sets as bitmasks), not
from the pipeline's inc750 cache; all sums are exact Python / int64 integers.
Checks, exactly the integer facts the closure generators and the glue decide:
  1. every value is an integer ≥ 0, nonzero only on ok cells (the AG25 table), ≤ ub (if the problem has one),
     0 on the problem's zero cells and outside its variable cells, ≥ 1 on its `one` cells;
  2. load(V) = Σ_{i ∈ V, j ∈ cols V} w_ij ≤ CAP for every closed V (all 360,905 blocks);
  3. every case c (or the --cases subset): obj_c · w_t − rhs_c ≥ 0 for its assigned table t.
--dfs also runs tools/ag25/multiclosure/mc_gen.py --simonly on the table list (the generator's own DFS
simulation; prints its node count; nothing is written).
Exit 0 = all pass, 1 = a check failed.
"""
import json, os, re, subprocess, sys, tempfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import ag25 as g  # noqa: E402

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
MCGEN = os.environ.get('MCGEN', os.path.join(os.path.dirname(HERE), 'ag25-multiclosure', 'mc_gen.py'))


def main():
    a = sys.argv[1:]
    if not a:
        print(__doc__); sys.exit(2)
    prob = json.load(open(a[0]))
    if '--tables' in a:
        files = a[a.index('--tables') + 1].split(','); asg = None; d = None
    else:
        d = a[1]
        files = []
        k = 0
        while os.path.exists(f'{d}/tables/{k}.json'):
            files.append(f'{d}/tables/{k}.json'); k += 1
        asg = json.load(open(f'{d}/assign.json')) if os.path.exists(f'{d}/assign.json') else None
    cap = int(prob['cap']); ub = prob.get('ub')
    var = set(int(x) for x in prob['cells']); zero = set(int(x) for x in prob.get('zero', []))
    one = set(int(x) for x in prob.get('one', []))
    bad = []
    tabs = []
    for fn in files:
        W = np.zeros((25, 30), dtype=np.int64)
        for key, v in json.load(open(fn)).items():
            i, j = map(int, key.split(','))
            x = i * 30 + j
            if not (isinstance(v, int) and v >= 0):
                bad.append(f'{fn}: {key} = {v!r} not a nonnegative integer')
            if (M[i] >> j) & 1:
                bad.append(f'{fn}: {key} is not an ok cell')
            if ub is not None and v > ub:
                bad.append(f'{fn}: {key} = {v} > ub {ub}')
            if x in zero or (x not in var and v):
                bad.append(f'{fn}: {key} = {v} on a zero / non-variable cell')
            W[i, j] = v
        for x in one:
            if W[x // 30, x % 30] < 1:
                bad.append(f'{fn}: cell {x // 30},{x % 30} must be ≥ 1')
        tabs.append(W)
    # 2. all closed sets
    bl = g.blocks()
    Pm = np.array([b[0] for b in bl], dtype=np.int64)
    Lm = np.array([b[1] for b in bl], dtype=np.int64)
    Pb = ((Pm[:, None] >> np.arange(25)) & 1).astype(np.int64)      # blocks × rows
    Lb = ((Lm[:, None] >> np.arange(30)) & 1).astype(np.int64)      # blocks × cols
    maxload = []
    for t, W in enumerate(tabs):
        load = ((Lb @ W.T) * Pb).sum(1)
        ml = int(load.max()); maxload.append(ml)
        if ml > cap:
            b = int(load.argmax())
            bad.append(f'table {t}: closed set rows {list(g.bits(bl[b][0]))} cols {list(g.bits(bl[b][1]))} '
                       f'load {ml} > cap {cap}')
    # 3. cases
    only = None
    if '--cases' in a:
        only = set(a[a.index('--cases') + 1].split(','))
    margins = {}
    for c in prob['cases']:
        if only is not None and c['id'] not in only:
            continue
        if asg is not None and c['id'] not in asg:
            if only is None and d is not None and os.path.exists(f'{d}/report.json') and \
                    json.load(open(f'{d}/report.json')).get('mode') == 'group':
                continue
            bad.append(f'case {c["id"]}: no table assigned'); continue
        cand = [asg[c['id']]] if asg is not None else range(len(tabs))
        best = None
        for t in cand:
            W = tabs[t]
            tot = sum(int(v) * int(W[int(x) // 30, int(x) % 30]) for x, v in c['obj'].items())
            m = tot - int(c['rhs'])
            if best is None or m > best[1]:
                best = (t, m)
        margins[c['id']] = best
        if best[1] < 0:
            bad.append(f'case {c["id"]}: margin {best[1]} < 0 (table {best[0]})')
    mn = min(m for _, m in margins.values()) if margins else None
    print(f'verify: {len(tabs)} tables, max loads {maxload} (cap {cap}), max cell '
          f'{max(int(W.max()) for W in tabs) if tabs else 0}, {len(margins)} cases, min margin {mn}')
    if '--dfs' in a and tabs:
        with tempfile.TemporaryDirectory() as td:
            wl = os.path.join(td, 'wlist.txt')
            open(wl, 'w').write('\n'.join(os.path.abspath(f) for f in files) + '\n')
            r = subprocess.run([sys.executable, '-I', MCGEN, '--wlist', wl, '--cap', str(cap), '--simonly',
                                '--out', os.path.join(td, 'sim.lean')], capture_output=True, text=True)
            m = re.search(r'dfsM result (\w+), nodes (\d+)', r.stdout + r.stderr)
            print('mc_gen DFS simulation:', m.group(0) if m else (r.stdout + r.stderr)[-300:])
            if not m or m.group(1) != 'True':
                bad.append('mc_gen DFS simulation failed')
    for b in bad[:30]:
        print('FAIL', b)
    print('verify: OK' if not bad else f'verify: {len(bad)} failures')
    sys.exit(0 if not bad else 1)


if __name__ == '__main__':
    main()

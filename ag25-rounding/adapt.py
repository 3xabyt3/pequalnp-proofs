#!/usr/bin/env python3
"""adapt.py — build a round.py problem file (python3 -I).

  adapt.py reserve4af6 OUT.json [--p 4] [--need 30006] [--ub 324] [--cap 3000] [--lines auto|4,19,24]
      The 4af69d97a68b shape: ∀ p l, p = P0 → l ≠ 0 → (p ≠ 3 ∧ p ∉ A ∧ ¬ ok p l) → (L l ∩ A).card = 0 →
      ∀ P Q ⊆ (L l).erase p, P, Q nonempty, Disjoint → table w with
      g(insert p P) + g(insert p Q) + NEED ≤ Σ need·w, (w ≤ UB), ∀ X, g X ≤ CAP.
      Std form (reserve_gen template): --need 30006 --ub 324.  Raw unit statement: `+ 30000 <` and no bound
      on w: --need 30001 --ub none.  Cases are unordered {P, Q} (the objective is symmetric).
  adapt.py residual478 KBDIR OUT.json
      work/kb/residual478/<id>: spec.json (E, lo, cap, cell/cellmode), census.json, lp/<k>.json (scale-1 LP
      w over var = E minus the special cell); obj = 1 on var \\ rect A, rhs = LO + 1, LP w scaled by CAP.
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import ag25 as g  # noqa: E402

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
AS = {0, 1, 5, 6, 13, 23}
CS = {2, 4, 7, 8, 12, 19, 23, 24, 28}


def ok(i, j):
    return (M[i] >> j) & 1 == 0


def cols(X):
    return [j for j in range(30) if all(ok(i, j) for i in X)]


def reserve4af6(out, p=4, need=30006, ub=324, cap=3000, lines='auto'):
    cells = [i * 30 + j for i in range(25) for j in range(30) if ok(i, j)]
    needv = {x: 1 for x in cells if x // 30 != 3 and not (x // 30 in AS and x % 30 in CS)}

    def gv(X, v, sgn):
        for i in X:
            for j in cols(X):
                v[i * 30 + j] = v.get(i * 30 + j, 0) + sgn
    if lines == 'auto':
        Ls = [l for l in range(30) if l != 0 and p != 3 and p not in AS and not ok(p, l)
              and not ({i for i in range(25) if not ok(i, l)} & AS)]
    else:
        Ls = [int(x) for x in lines.split(',')]
    cases = []
    for l in Ls:
        pts = [i for i in range(25) if not ok(i, l) and i != p]
        for mask in range(3 ** len(pts)):
            P, Q, m = set(), set(), mask
            for t in pts:
                d = m % 3; m //= 3
                if d == 1:
                    P.add(t)
                elif d == 2:
                    Q.add(t)
            if P and Q and min(P) < min(Q):
                v = dict(needv)
                gv(P | {p}, v, -1); gv(Q | {p}, v, -1)
                cases.append({'id': f'l{l}:P{"-".join(map(str, sorted(P)))}:Q{"-".join(map(str, sorted(Q)))}',
                              'obj': {str(x): c for x, c in v.items() if c}, 'rhs': need, 'hint': f'l{l}'})
    d = {'name': f'reserve4af6 p={p} lines={Ls} need={need} ub={ub} cap={cap}', 'cap': cap, 'ub': ub,
         'cells': cells, 'cases': cases}
    json.dump(d, open(out, 'w'))
    print(d['name'], len(cases), 'cases')


def residual478(kbdir, out):
    spec = json.load(open(kbdir + '/spec.json'))
    cases = json.load(open(kbdir + '/census.json'))['cases']
    E, cap, lo = spec['E'], spec['cap'], spec['lo']
    cell = spec['cell'][0] * 30 + spec['cell'][1] if spec['cell'] else None
    var = [x for x in E if x != cell]
    d = {'name': f'residual478 {spec["tid"]}', 'cap': cap, 'ub': None, 'cells': var, 'cases': [], 'lp': {}}
    if cell is not None:
        d['zero' if spec['cellmode'] == 'zero' else 'one'] = [cell]
        if spec['cellmode'] != 'zero':
            d['cells'] = var + [cell]
    for k, A in enumerate(cases):
        P = g.mk(A); rA = set(g.cells((P, g.cols(P))))
        cid = str(k)
        d['cases'].append({'id': cid, 'A': A, 'obj': {str(x): 1 for x in var if x not in rA}, 'rhs': lo + 1})
        fn = f'{kbdir}/lp/{k}.json'
        if os.path.exists(fn):
            r = json.load(open(fn))
            if 'w' in r:
                d['lp'][cid] = {'t': r['s'] * cap - (lo + 1), 'w': {str(x): v * cap for x, v in zip(var, r['w'])}}
    json.dump(d, open(out, 'w'))
    print(d['name'], len(cases), 'cases,', len(d['lp']), 'with LP')


if __name__ == '__main__':
    a = sys.argv[1:]
    if not a:
        print(__doc__); sys.exit(2)
    if a[0] == 'reserve4af6':
        kw = {}
        for k in ('p', 'need', 'cap'):
            if '--' + k in a:
                kw[k] = int(a[a.index('--' + k) + 1])
        if '--ub' in a:
            v = a[a.index('--ub') + 1]; kw['ub'] = None if v == 'none' else int(v)
        if '--lines' in a:
            kw['lines'] = a[a.index('--lines') + 1]
        reserve4af6(a[1], **kw)
    elif a[0] == 'residual478':
        residual478(a[1], a[2])
    else:
        print(__doc__); sys.exit(2)

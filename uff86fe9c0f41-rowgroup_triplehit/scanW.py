# scan ROW group LP over a list of W0 sets (each: pairs with W ⊇ W0); args: --sets "2,4,8;2,7,8" or --admissible6/--count
import sys, time, itertools, argparse
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import rowgroup_lib as rg
import numpy as np
from common import Rb, Cb, nr
ap = argparse.ArgumentParser(); ap.add_argument('--sets', default=''); ap.add_argument('--adm', type=int, default=0)
ap.add_argument('--count', action='store_true'); ap.add_argument('--start', type=int, default=0); ap.add_argument('--stop', type=int, default=999)
ap.add_argument('--budget', type=float, default=60); ap.add_argument('--caps', action='store_true'); ap.add_argument('--total', type=float, default=280)
a = ap.parse_args(); T0 = time.time()
others = [4, 7, 8, 12, 19, 23, 24, 28]
if a.adm:
    L = [[2] + list(c) for c in itertools.combinations(others, a.adm - 1) if (4 in c or 7 in c) and not (24 in c and 28 in c)]
else:
    L = [[int(x) for x in s.split(',')] for s in a.sets.split(';')]
L = L[a.start:a.stop]
for W in L:
    Wm = np.zeros(30, bool); Wm[W] = True
    nh = int((Rb[:, [0, 1]].all(1) & Cb[:, 2] & Cb[:, Wm].all(1) & (nr >= 2)).sum())
    if a.count or nh == 0:
        print('W0', W, 'hits', nh, 'VACUOUS' if nh == 0 else '', flush=True); continue
    if time.time() - T0 > a.total: print('stop (time)'); break
    ns = argparse.Namespace(W=','.join(map(str, W)), H='0,1', caps=a.caps, K=11, hitfilt='True', budget=a.budget, tag='W' + '_'.join(map(str, W)), nowcheck=False)
    best, nh, fun = rg.solve(ns, verbose=False)
    print('W0', W, 'hits', nh, 'safe %.4f lp %.4f' % (best, fun), 'CLOSED' if best > 14 else 'OPEN', 't %.0f' % (time.time() - T0), flush=True)

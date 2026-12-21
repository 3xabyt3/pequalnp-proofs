#!/usr/bin/env python3
# tool: AG25 three-box cover counterexample search: first box R0 (rows R0, cols C0) fixed; two 'small' boxes (rows {0,q}+<=s2 more) and one 5-row box Rl; find triples whose union of H-cells (zero cells outside R0 x C0, row 0 excluded) exceeds |H|-KEEP
# in: [--r0 0,1,5,6,13,23] [--qs 4,7,18] [--excl 11,19,17,20] [--smax 2] [--lrows 4] [--keep 425] [--cov] [--priv] [--show 40]   out: per-q max union, OVERALL line, list of triples reaching union >= |H|-KEEP+1 (q, I1, I2, Rl, size)
# by: linux-harvest-B 2026-12-20 (from w5/u8b65/f.py, w2/p71b0/en.py, w6/sdbf/ex3.py)
"""Cover-union census over the AG(2,5) 25x30 zero pattern (python3 -I; self-contained, stdlib only).

H = zero cells (p,j), p != 0, outside R0 x cols(R0).  KEEP is the target: a counterexample is a triple of boxes whose
union of H-cells has more than |H|-KEEP cells.  For each q in --qs the 'small' rows sets are I = {0,q}+X, X a subset of
the other rows (not in --excl, |X| <= --smax); the large set Rl = {0}+4 rows (--lrows) not containing q.
--cov   require the three boxes to cover all row-0 zero columns outside C0 ('need0').
--priv  require each box to own a private column outside C0 (not covered by the other two).
Pairs (a<=b) of small sets are pruned by 'union + 40 <= LIM'; Rl scanned in descending cell count with early break.
Prints 'q Q max union M limit L', 'OVERALL max union G limit L TRUE|violations exist', the number W of triples with
union >= 107 (= LIM+1 for the default) and the first --show of them.
"""
import sys, argparse
from itertools import combinations

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
z = lambda p, j: not (M[p] >> j) & 1
ints = lambda s: [int(x) for x in s.split(',') if x != '']

ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
ap.add_argument('--r0', default='0,1,5,6,13,23')
ap.add_argument('--qs', default='4,7,18')
ap.add_argument('--excl', default='11,19,17,20')
ap.add_argument('--smax', type=int, default=2)
ap.add_argument('--lrows', type=int, default=4)
ap.add_argument('--keep', type=int, default=425)
ap.add_argument('--cov', action='store_true')
ap.add_argument('--priv', action='store_true')
ap.add_argument('--show', type=int, default=40)
a = ap.parse_args()
R0 = ints(a.r0); EXCL = ints(a.excl)


def C(R): return [j for j in range(30) if all(z(p, j) for p in R)]


C0 = set(C(R0))
H = {(p, j) for p in range(1, 25) for j in range(30) if z(p, j)} - {(p, j) for p in R0 for j in C0}
idx = {c: n for n, c in enumerate(sorted(H))}
need0 = sum(1 << j for j in range(30) if z(0, j) and j not in C0)
c0m = sum(1 << j for j in C0)


def info(R):
    c = C(R); m = 0
    for p in R:
        for j in c:
            if (p, j) in idx: m |= 1 << idx[(p, j)]
    return m, sum(1 << j for j in c)


LIM = len(H) - a.keep
Ls = []
for X in combinations(range(1, 25), a.lrows):
    m, cm = info([0] + list(X)); Ls.append((m.bit_count(), m, cm, set(X)))
Ls.sort(key=lambda t: -t[0])
gbest = 0
W = []
for q in ints(a.qs):
    rest = [p for p in range(1, 25) if p != q and p not in EXCL]
    Is = []
    for s in range(0, a.smax + 1):
        for X in combinations(rest, s):
            R = [0, q] + list(X); m, cm = info(R); Is.append((m, cm, R))
    best = 0
    for i in range(len(Is)):
        for k in range(i, len(Is)):
            U = Is[i][0] | Is[k][0]; cu = Is[i][1] | Is[k][1]; nu = U.bit_count()
            if nu + 40 <= LIM: continue
            for (n, m, cm, S) in Ls:
                if nu + n <= LIM: break
                if q in S: continue
                if a.cov and (need0 & ~(cu | cm)): continue
                if a.priv:
                    ca, cb = Is[i][1], Is[k][1]
                    if not (ca & ~(c0m | cb | cm)) or not (cb & ~(c0m | ca | cm)) or not (cm & ~(c0m | ca | cb)): continue
                t = (U | m).bit_count()
                if t >= LIM + 1: W.append((q, Is[i][2], Is[k][2], sorted(S), t))
                if t > best: best = t
    print('q', q, 'max union', best, 'limit', LIM, flush=True); gbest = max(gbest, best)
print('OVERALL max union', gbest, 'limit', LIM, 'TRUE' if gbest <= LIM else 'violations exist')
print(len(W)); [print(w) for w in W[:a.show]]

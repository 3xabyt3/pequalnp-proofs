#!/usr/bin/env python3
# tool: count ordered triples (A,B,C) of maximal-block row sets through a column whose union is exactly the 20 points off a line (A of the top size first), by superset-sum (zeta) transform over 2^20 masks
# in: [--line-col 25] [--line-pts 0,1,2,3,4] [--kmin 5] [--kmax 8] [--cap-small 15] [--cap-large 14] [--small-k 6]   out: 'D sets N Counter(size)', 'ordered (A of size kmax first, B, C) with A∪B∪C = all 20: T'
# by: linux-harvest-B 2026-12-20 (from w2/pe8cf/dcen.py)
"""python3 -I; needs numpy; self-contained (own maximal-block enumeration).

D sets = row sets P of maximal blocks (P, cols P) with column --line-col in cols, kmin <= |P| <= kmax and
|P|+|cols P| <= cap (cap-small if |P| <= small-k else cap-large), restricted to the points off the line (the
--line-pts are removed; 20 points remain, re-indexed).  Count ordered triples with A in the size-kmax sets and
A|B|C = everything: for each A, #(B,C) = sum over B of f[need(B)] where f[m] = #{C superset of m} (zeta transform)
and need = complement(A) minus B.
"""
import argparse, collections
import numpy as np

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
pc = lambda x: bin(x).count('1')


def cols(U):
    c = F30
    for i in range(25):
        if U >> i & 1: c &= ZROW[i]
    return c


def blocks():
    seen = {F25}; st = [F25]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen: seen.add(V); st.append(V)
    return [(U, cols(U)) for U in seen if cols(U)]


ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
ap.add_argument('--line-col', type=int, default=25)
ap.add_argument('--line-pts', default='0,1,2,3,4')
ap.add_argument('--kmin', type=int, default=5); ap.add_argument('--kmax', type=int, default=8)
ap.add_argument('--cap-small', type=int, default=15); ap.add_argument('--cap-large', type=int, default=14)
ap.add_argument('--small-k', type=int, default=6)
a = ap.parse_args()
lp = [int(x) for x in a.line_pts.split(',')]
off = [p for p in range(25) if p not in lp]; pos = {p: i for i, p in enumerate(off)}; n = len(off)
Ds = []
for P, L in blocks():
    k = pc(P); c = pc(L)
    if L >> a.line_col & 1 and a.kmin <= k <= a.kmax and k + c <= (a.cap_small if k <= a.small_k else a.cap_large):
        m = 0
        for p in off:
            if P >> p & 1: m |= 1 << pos[p]
        assert pc(m) == k
        Ds.append(m)
print('D sets', len(Ds), collections.Counter(pc(m) for m in Ds))
FULL = (1 << n) - 1
f = np.zeros(1 << n, np.int64)
for m in Ds: f[m] += 1
for b in range(n):
    bit = 1 << b
    idx = np.arange(1 << n); sel = idx[(idx & bit) == 0]
    f[sel] += f[sel | bit]
top = [m for m in Ds if pc(m) == a.kmax]
Dn = np.array(Ds, np.int64)
tot = 0
for A in top:
    need = (FULL & ~A) & ~Dn
    tot += int(f[need].sum())
print('ordered (A of size %d first, B, C) with A∪B∪C = all %d: %d' % (a.kmax, n, tot))

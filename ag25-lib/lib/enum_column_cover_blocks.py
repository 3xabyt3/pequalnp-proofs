#!/usr/bin/env python3
# tool: exact covers of one column's zero set Z(j) (20 rows) by 1 or 2 maximal zero blocks through column j (|cols| <= MAXC): minimum sum of block widths per (number of blocks e, number of special-shape blocks)
# in: [COL=0] [--maxcols 9] [--special 6x9]   out: 'column j blocks through it N distinct row sets M' + 'e<=2 covers: [((e, n_special), min_sum_cols), ...]'
# by: linux-harvest-B 2026-12-20 (from w5/uc89c/colcover_c89c.py)
"""python3 -I; self-contained (own maximal-block enumeration, ~4 s).

Blocks = maximal zero rectangles (U, cols U) of the AG(2,5) 25x30 pattern.  Through column j only blocks with
|cols| <= --maxcols are used.  A cover of column j's zero rows Z(j) uses one block with rows == Z(j) (e=1) or two
blocks whose row sets together contain Z(j) (e=2, pairs a<=b of distinct row sets, neither equal to Z(j)).
'special' counts blocks of a given |rows|x|cols| shape (default 6x9).  Result: for each (e, #special) the minimal
total column count sum|cols(B)|.
"""
import sys, argparse

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
pc = lambda m: bin(m).count('1')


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
ap.add_argument('col', nargs='?', type=int, default=0)
ap.add_argument('--maxcols', type=int, default=9)
ap.add_argument('--special', default='6x9')
a = ap.parse_args()
j = a.col; sr, sc = (int(x) for x in a.special.split('x'))
Z = ZCOL[j]
th = [b for b in blocks() if b[1] >> j & 1 and pc(b[1]) <= a.maxcols]
best = {}
for P, L in th:
    k = (pc(L), 1 if pc(P) == sr and pc(L) == sc else 0)
    best.setdefault(P, []).append(k)
masks = [m for m in best if m != Z]
print('column', j, 'blocks through it', len(th), 'distinct row sets', len(masks))
res = {}
def upd(e, n69, s):
    key = (e, n69); res[key] = min(res.get(key, 99), s)
for P in masks:
    if P == Z:
        for b, s69 in best[P]: upd(1, s69, b)
import numpy as np
arr = np.array(masks, dtype=np.int64)
for i, P in enumerate(masks):
    need = Z & ~P
    for k in np.nonzero((need & ~arr[i:]) == 0)[0]:
        Q = masks[i + int(k)]
        for b1, s1 in best[P]:
            for b2, s2 in best[Q]: upd(2, s1 + s2, b1 + b2)
print('e<=2 covers:', sorted(res.items()))

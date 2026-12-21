#!/usr/bin/env python3
# tool: for a cell set E = zero cells of the AG25 pattern minus excluded rectangles/boxes: |E|, the maximum number of E-cells in one maximal zero rectangle, the maximum over k-row boxes, and the cap through each pin cell (max E-cells in a maximal rectangle containing the pin)
# in: [--rect 0,1,5,6,13,23:2,4,7,8,12,19,23,24,28 ...] [--box 1,5,10,19 ...] [--kbox 4] [--pins 2,18;11,7;...]   out: '|E| n', 'max E-cells in a maximal rectangle X', 'max T0 (K-row box) Y', 'caps through pins [..]'
# by: linux-harvest-B 2026-12-20 (from w6/s5e95/cnt.py)
"""python3 -I; self-contained (own maximal-block enumeration, ~4 s).

--rect ROWS:COLS  excludes the cells ROWS x COLS (explicit rectangle); --box ROWS excludes ROWS x cols(ROWS) (the box
of the rows).  Both repeatable.  Defaults reproduce w6/s5e95: A1xA2 and the box of rows {1,5,10,19}.
Maximal rectangles = (U, cols U) for the closed row sets U; max E-cells = max over them of sum_{i in U} |E_i & cols U|.
--kbox K: also the maximum over all K-subsets of rows of the box (rows, cols(rows)).  --pins 'i,j;i,j': for each pin
the max over maximal rectangles containing it.
"""
import argparse
from itertools import combinations

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
pc = lambda m: bin(m).count('1')
mask = lambda xs: sum(1 << x for x in xs)


def cols(rows):
    c = F30
    for i in rows: c &= ZROW[i]
    return c


def blocks():
    seen = {F25}; st = [F25]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen: seen.add(V); st.append(V)
    return [(U, cols([i for i in range(25) if U >> i & 1])) for U in seen]


ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
ap.add_argument('--rect', action='append', default=None)
ap.add_argument('--box', action='append', default=None)
ap.add_argument('--kbox', type=int, default=4)
ap.add_argument('--pins', default='')
a = ap.parse_args()
rects = a.rect if a.rect is not None else ['0,1,5,6,13,23:2,4,7,8,12,19,23,24,28']
boxes = a.box if a.box is not None else ['1,5,10,19']
Em = ZROW[:]
for r in rects:
    R, C = (mask(int(x) for x in s.split(',')) for s in r.split(':'))
    for i in range(25):
        if R >> i & 1: Em[i] &= ~C
for b in boxes:
    R = [int(x) for x in b.split(',')]; C = cols(R)
    for i in R: Em[i] &= ~C
print('|E|', sum(pc(m) for m in Em))
BL = [(U, L) for U, L in blocks() if L]
load = lambda U, L: sum(pc(Em[i] & L) for i in range(25) if U >> i & 1)
print('max E-cells in a maximal rectangle', max(load(U, L) for U, L in BL))
def boxE(rows):
    c = cols(rows); return sum(pc(Em[i] & c) for i in rows)
print('max T0 (%d-row box)' % a.kbox, max(boxE(r) for r in combinations(range(25), a.kbox)))
if a.pins:
    pins = [tuple(int(x) for x in p.split(',')) for p in a.pins.split(';')]
    print('pins in E', [bool(Em[i] >> j & 1) for i, j in pins])
    print('caps through pins', [max(load(U, L) for U, L in BL if U >> i & 1 and L >> j & 1) for i, j in pins])

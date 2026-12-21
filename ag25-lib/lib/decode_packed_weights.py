#!/usr/bin/env python3
# tool: decode a packed weight literal of a Main.lean (one big natural, or one natural per row) into per-cell weights W[i,j] on the AG(2,5) 25x30 zero table
# in: --masks a,b,.. (25 row masks; bit j set = cell (i,j) is NOT ok) --value N | hex:FILE | ofdigits:BASE:a,b,c (N = sum a_k BASE^k) | list:u0,u1,.. (perrow) --mode flat|perrow|grid --base B [--exclude-rect ROWS (repeat, e.g. 3,10) --exclude-box ROWS:COLS --exclude-cell i,j --drop-row R] [--fmt dict|grid]   out: JSON on stdout (dict "i,j"->w nonzero only, or 25x30 list); summary on stderr
# by: linux-harvest-D 2026-12-20 (from work/scratch/w2/p8e68/tab.py, w2/pf32e/census.py, w2/p53f1/dec.py, w2/pc86e/a.py)
"""Modes:
  flat   : cells E = ok cells (zero bit) minus exclusions, sorted by 30*i+j; W[E[k]] = digit k of N in base B
           (p3946, pf32e: base 18, E = ok cells minus A x T minus rect({2,9,18}) minus rect({11,18}))
  perrow : W[i, j] = (u[i] // B^k) % B with k = index of j among the ok cells of row i (p8e68: base 159)
  grid   : W[i, j] = (N >> (B*(30*i+j))) % 2^B, B = bits per cell, all 750 cells (pc86e: 4 bits, W.txt hex)
  --exclude-rect ROWS : the closed rectangle ROWS x cols(ROWS) (cols(S) = columns ok on every row of S)
  --exclude-box ROWS:COLS : the box ROWS x COLS    --drop-row R : every cell of row R"""
import argparse, json, sys
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('--masks', required=True); ap.add_argument('--value', required=True)
ap.add_argument('--mode', choices=['flat', 'perrow', 'grid'], default='flat'); ap.add_argument('--base', type=int, required=True)
ap.add_argument('--exclude-rect', action='append', default=[]); ap.add_argument('--exclude-box', action='append', default=[])
ap.add_argument('--exclude-cell', action='append', default=[]); ap.add_argument('--drop-row', type=int, action='append', default=[])
ap.add_argument('--fmt', choices=['dict', 'grid'], default='dict')
a = ap.parse_args()
M = [int(x) for x in a.masks.split(',')]
ok = lambda i, j: not (M[i] >> j) & 1
ints = lambda s: [int(x) for x in s.split(',') if x != '']
def cols(S): return [j for j in range(30) if all(ok(i, j) for i in S)]
v = a.value
if v.startswith('hex:'): val = int(open(v[4:]).read().strip(), 16)
elif v.startswith('ofdigits:'):
    _, b, lst = v.split(':'); val = sum(int(x) * int(b) ** k for k, x in enumerate(lst.split(',')))
elif v.startswith('list:'): val = ints(v[5:])
else: val = int(v.replace('_', ''))
W = {}
if a.mode == 'perrow':
    for i in range(25):
        for j in range(30):
            if ok(i, j):
                k = sum(1 for t in range(j) if ok(i, t))
                W[(i, j)] = val[i] // a.base ** k % a.base
elif a.mode == 'grid':
    for i in range(25):
        for j in range(30): W[(i, j)] = (val >> (a.base * (30 * i + j))) % (1 << a.base)
else:
    ex = set()
    for r in a.exclude_rect:
        S = ints(r); ex |= {(i, j) for i in S for j in cols(S)}
    for b in a.exclude_box:
        r, c = b.split(':'); ex |= {(i, j) for i in ints(r) for j in ints(c)}
    for c in a.exclude_cell: x, y = ints(c); ex.add((x, y))
    E = sorted([(i, j) for i in range(25) for j in range(30) if ok(i, j) and (i, j) not in ex and i not in a.drop_row], key=lambda q: 30 * q[0] + q[1])
    dig = []; n = val
    while n: dig.append(n % a.base); n //= a.base
    if len(dig) > len(E): print('WARN: more digits than cells', len(dig), len(E), file=sys.stderr)
    W = {q: (dig[k] if k < len(dig) else 0) for k, q in enumerate(E)}
print('cells', len(W), 'sum', sum(W.values()), 'max', max(W.values()), file=sys.stderr)
if a.fmt == 'grid': json.dump([[W.get((i, j), 0) for j in range(30)] for i in range(25)], sys.stdout)
else: json.dump({f'{i},{j}': w for (i, j), w in W.items() if w}, sys.stdout)
print()

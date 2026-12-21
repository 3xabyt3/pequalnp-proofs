#!/usr/bin/env python3
# tool: census of closed row sets U (row DROP removed) of the AG25 pattern that carry heavy weight: >= MINE cells of E = zero cells minus excluded boxes, E-weight > THR, restricted to a bitmask key window and 'small' sets; prints case keys and 4 balanced key bounds for sharding
# in: STATEMENT.lean|--w a,b,c [--wbase18 HEX] [--drop 18] [--tcols 2,4,7,..] [--box 2,18 ...] [--key-lo 0 --key-hi N] [--mine 19] [--thr 308] [--small 7,6] [--bounds-out bounds.txt]   out: 'E n wl m', 'cases N', first cases, sorted keys, 'bounds lo q1 q2 q3 hi'
# by: linux-harvest-B 2026-12-20 (from w3/25db/cnt.py, w2/p3ceda/census_ns.py)
"""python3 -I; self-contained.

E = {(i,j) zero cell} minus A x T (T = --tcols, A = all rows zero on every T column) minus cells(box) for every
--box ROWS (cells of the closed box: rows ROWS x cols(ROWS)).  Weights: w[q] for q in E sorted by 30*i+j, from the
Lean statement's `let w:=fun p : X => ([ ... ]` list (or --w list, or --wbase18 HEX: digit k in base 18 = w of the k-th
cell of E; cells beyond the list weigh 0).  Closed sets are rows(c) minus the dropped row for c in the lattice of
intersections of the row zero-column masks; a set is skipped if some other non-dropped row is zero on all of cols(U).
Case = key (bitmask of U) in [key-lo, key-hi), small (|U| <= small[0] or |cols U| <= small[1]), >= mine E-cells in
U x cols(U), E-weight sum > thr.  Bounds: key-lo, the quartile keys of the cases, key-hi (written to --bounds-out).
"""
import re, sys, argparse

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
ap.add_argument('statement', nargs='?')
ap.add_argument('--w'); ap.add_argument('--wbase18')
ap.add_argument('--drop', type=int, default=18)
ap.add_argument('--tcols', default='2,4,7,8,12,19,23,24,28')
ap.add_argument('--box', action='append', default=None, help='rows of an excluded closed box, repeatable')
ap.add_argument('--key-lo', type=int, default=0); ap.add_argument('--key-hi', type=int, default=1 << 25)
ap.add_argument('--mine', type=int, default=19); ap.add_argument('--thr', type=int, default=308)
ap.add_argument('--small', default='7,6')
ap.add_argument('--bounds-out', default='bounds.txt')
a = ap.parse_args()
boxes = [[int(x) for x in b.split(',')] for b in (a.box if a.box is not None else ['2,18', '11,18,20'])]
if a.w: wl = [int(x) for x in a.w.split(',')]
elif a.statement:
    wl = [int(x) for x in re.search(r'let w:=fun p : X => \(\[([0-9,]+)\]', open(a.statement).read()).group(1).split(',')]
else: wl = None
F = (1 << 30) - 1; Z = [(~m) & F for m in M]; z = lambda i, j: Z[i] >> j & 1
T = [int(x) for x in a.tcols.split(',')]; A = [i for i in range(25) if all(z(i, j) for j in T)]
def cols(S):
    c = F
    for i in S: c &= Z[i]
    return c
def hit(S, i, j): return i in S and cols(S) >> j & 1
E = [(i, j) for i in range(25) for j in range(30) if z(i, j) and not (i in A and j in T) and not any(hit(set(b), i, j) for b in boxes)]
Es = sorted(E, key=lambda q: 30 * q[0] + q[1]); idx = {q: k for k, q in enumerate(Es)}
if a.wbase18:
    N = int(a.wbase18, 16); w = {q: (N // 18 ** k) % 18 for k, q in enumerate(Es)}
else:
    w = {q: (wl[idx[q]] if idx[q] < len(wl) else 0) for q in Es}
print('E', len(E), 'wl', len(wl) if wl else 'base18')
sm_r, sm_c = (int(x) for x in a.small.split(','))
lat = {F}
for i in range(25): lat |= {c & Z[i] for c in lat}
seen = set(); cases = []
for c in lat:
    S = frozenset(i for i in range(25) if i != a.drop and Z[i] & c == c)
    if S in seen: continue
    seen.add(S); cc = cols(S)
    if any(i != a.drop and i not in S and Z[i] & cc == cc for i in range(25)): continue
    key = sum(1 << i for i in S)
    if not (a.key_lo <= key < a.key_hi): continue
    sm = len(S) <= sm_r or bin(cc).count('1') <= sm_c
    rs = [q for q in E if q[0] in S and cc >> q[1] & 1]
    if sm and len(rs) >= a.mine and sum(w[q] for q in rs) > a.thr: cases.append((sorted(S), len(rs)))
print('cases', len(cases)); print(cases[:10])
ks = sorted(sum(1 << i for i in S) for S, _ in cases)
print('keys', ks)
if ks:
    q = [ks[0]] + [ks[(len(ks) * k) // 4] for k in (1, 2, 3)]
    print('bounds', [a.key_lo] + q[1:] + [a.key_hi])
    open(a.bounds_out, 'w').write(' '.join(map(str, [a.key_lo] + q[1:] + [a.key_hi])))

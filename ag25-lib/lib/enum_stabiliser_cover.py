#!/usr/bin/env python3
# tool: stabiliser of a row set (and its column set) in the 12,000 AG(2,5) collineations, then greedy choice of group elements that map every 'bad' closed K-subset of a pool to a smaller bitmask (symmetry reduction of a case list)
# in: [--first 0,1,5,6,13,23] [--pool 1-10] [--k 3] [--maxkey 4624] [--good 14,28,...|--good-file f] [--out sym.json]   out: 'closed in list G closed NOT in list B [...]', 'stabiliser size S', 'elements needed N', JSON [[g,h],...] (g = point perm, h = line perm)
# by: linux-harvest-B 2026-12-20 (from w2/e27a.py, w2/f720.py)
"""python3 -I; self-contained.

Points p = 5x+y of AG(2,5); lines 0..24 = {(x,y): a*x+... } and 25..29 as in the AG25 table (free(p,l) = the table's
zero cell).  Steps: (1) enumerate K-subsets S of the pool whose mask m = sum 2^p is < --maxkey and which are closed
(no row outside S is zero on all of cols(S)); those whose mask is not in --good are 'bad'.  (2) stabiliser = affine maps
g(x,y) = A(x,y)+t over GF(5) preserving the --first row set and the induced line map preserving cols(first); the induced
line map h is checked against the table.  (3) greedy: repeatedly pick the stabiliser element that maps the most
remaining bad sets to a smaller mask; print UNCOVERED if none helps.
"""
import itertools, json, argparse


def free(p, l):
    if l < 25: return (l // 5 * (p // 5) + l % 5) % 5 != p % 5
    return p // 5 != l % 5


def cols(S): return [l for l in range(30) if all(free(p, l) for p in S)]


def rng(s):
    out = []
    for t in s.split(','):
        lo, _, hi = t.partition('-'); out += list(range(int(lo), int(hi or lo) + 1))
    return out


ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
ap.add_argument('--first', default='0,1,5,6,13,23')
ap.add_argument('--pool', default='1-10')
ap.add_argument('--k', type=int, default=3)
ap.add_argument('--maxkey', type=int, default=4624)
ap.add_argument('--good', default='')
ap.add_argument('--good-file', help='JSON list of good masks')
ap.add_argument('--out', default='stabiliser_cover.json')
a = ap.parse_args()
LIST = set(int(x) for x in a.good.split(',') if x)
if a.good_file: LIST |= set(json.load(open(a.good_file)))
bad = []; good = 0
for S in itertools.combinations(rng(a.pool), a.k):
    m = sum(2 ** p for p in S)
    if m >= a.maxkey: continue
    C = cols(S)
    if not all((p in S) or not all(free(p, l) for l in C) for p in range(25)): continue
    if m in LIST: good += 1
    else: bad.append((S, m))
print('closed in list', good, 'closed NOT in list', len(bad), bad[:20])
first = [int(x) for x in a.first.split(',')]; CF = set(cols(first))
def pt(x, y): return 5 * (x % 5) + (y % 5)
lines = [frozenset(p for p in range(25) if not free(p, l)) for l in range(30)]
idx = {L: i for i, L in enumerate(lines)}
G = []
for A, B, C_, D in itertools.product(range(5), repeat=4):
    if (A * D - B * C_) % 5 == 0: continue
    for t1, t2 in itertools.product(range(5), repeat=2):
        g = [pt(A * (p // 5) + B * (p % 5) + t1, C_ * (p // 5) + D * (p % 5) + t2) for p in range(25)]
        if set(g[p] for p in first) != set(first): continue
        h = [idx[frozenset(g[p] for p in lines[l])] for l in range(30)]
        if set(h[l] for l in CF) != CF: continue
        assert all(free(g[p], h[l]) == free(p, l) for p in range(25) for l in range(30))
        G.append((g, h))
print('stabiliser size', len(G))
rem = set(S for S, m in bad); chosen = []
while rem:
    best = max(G, key=lambda gh: sum(1 for S in rem if sum(2 ** gh[0][p] for p in S) < sum(2 ** p for p in S)))
    cov = {S for S in rem if sum(2 ** best[0][p] for p in S) < sum(2 ** p for p in S)}
    if not cov: print('UNCOVERED', rem); break
    chosen.append(best); rem -= cov
print('elements needed', len(chosen))
json.dump([[g, h] for g, h in chosen], open(a.out, 'w'))

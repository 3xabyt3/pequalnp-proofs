#!/usr/bin/env python3
# tool: choose the 3-row membership chain cut (a ∈ X / a ∉, b ∈ / a,b ∉, c ∈ / rest) that splits a case list most evenly (min of the largest child), over all ordered row triples
# in: cases.json (list of row masks, row lists, or pairs/tuples -> --side k) [--side k|all] [--nbits 25] [--exclude 2,..] [--top N]   out: 'best side max a b c [g0 g1 g2 g3]' per side (+ top N), JSON with --json
# by: linux-harvest 2026-12-20 (from w2/p0989/census.py, w2/pcef3/census.py, w2/p2037/census.py)
"""Row-chain cut chooser (python3 -I).  The scratch loop

    for a,b,c in itertools.permutations(range(25),3):
        g=[0,0,0,0]; for r in cases: g[0 if r>>a&1 else 1 if r>>b&1 else 2 if r>>c&1 else 3]+=1
        best = first triple (lexicographic) with the smallest max(g)

vectorised with numpy (pair/triple co-occurrence counts), same answer and same tie-break (lexicographic first,
side 0 before side 1 when --side all).  Cases: a JSON list whose items are ints (bit masks), lists of ints (row
sets), or lists/tuples of masks (pairs (s,t): pick the component with --side).  Feed the triple to
split/emit_case_chain_split.py (--case 'a ∈ X' ...).  Prints child sizes; it does not prove anything.
"""
import sys, json, argparse
import numpy as np


def to_mask(x):
    if isinstance(x, int):
        return x
    return sum(1 << int(i) for i in x)


def best_chain(masks, nbits=25, exclude=(), top=1):
    n = len(masks)
    X = np.array([[m >> i & 1 for i in range(nbits)] for m in masks], np.int64).reshape(n, nbits)
    N1 = X.sum(0)                                   # |a|
    N2 = X.T @ X                                    # |a ∧ b|
    N3 = ((X[:, :, None] * X[:, None, :]).reshape(n, nbits * nbits).T @ X).reshape(nbits, nbits, nbits)
    a = np.arange(nbits)
    A, B, C = np.meshgrid(a, a, a, indexing='ij')
    g0 = N1[A]
    g1 = N1[B] - N2[A, B]
    g2 = N1[C] - N2[A, C] - N2[B, C] + N3[A, B, C]
    g3 = n - g0 - g1 - g2
    G = np.stack([g0, g1, g2, g3], -1)
    mx = G.max(-1).astype(float)
    bad = (A == B) | (A == C) | (B == C)
    for e in exclude:
        bad |= (A == e) | (B == e) | (C == e)
    mx[bad] = np.inf
    order = np.argsort(mx.ravel(), kind='stable')[:top]
    out = []
    for f in order:
        i, j, k = np.unravel_index(f, mx.shape)
        out.append((int(mx[i, j, k]), int(i), int(j), int(k), [int(v) for v in G[i, j, k]]))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cases')
    ap.add_argument('--side', default=None, help="component index for tuple items, or 'all' (default all for tuples)")
    ap.add_argument('--nbits', type=int, default=25)
    ap.add_argument('--exclude', default='', help='rows never used in the chain, e.g. 2')
    ap.add_argument('--top', type=int, default=1)
    ap.add_argument('--items', choices=['auto', 'mask', 'rows', 'tuple'], default='auto',
                    help='item type (auto: int = mask; list of ints all < nbits = row set; else tuple of masks)')
    ap.add_argument('--json')
    a = ap.parse_args()
    items = json.load(open(a.cases))
    if isinstance(items, dict) and 'cases' in items:
        items = items['cases']
    excl = [int(x) for x in a.exclude.split(',') if x]
    tup = a.items == 'tuple' or a.items == 'auto' and bool(items) and isinstance(items[0], (list, tuple)) and isinstance(items[0][0], (list, tuple, int)) \
        and not all(isinstance(v, int) and v < a.nbits for v in items[0])
    if tup:
        sides = list(range(len(items[0]))) if a.side in (None, 'all') else [int(a.side)]
    else:
        sides = [None]
    if a.items == 'rows' or a.items == 'mask':
        sides = [None]
    res = {}
    overall = None
    for sd in sides:
        masks = [to_mask(it if sd is None else it[sd]) for it in items]
        r = best_chain(masks, a.nbits, excl, a.top)
        res['all' if sd is None else str(sd)] = r
        for t in r:
            print('side', '-' if sd is None else sd, 'max', t[0], 'a b c', t[1], t[2], t[3], 'children', t[4])
        if overall is None or r[0][0] < overall[1][0]:
            overall = (sd, r[0])
    print('best', overall[1][0], 'side', '-' if overall[0] is None else overall[0], 'a b c', *overall[1][1:4],
          'children', overall[1][4], 'of', len(items))
    if a.json:
        json.dump(res, open(a.json, 'w'))


if __name__ == '__main__':
    main()

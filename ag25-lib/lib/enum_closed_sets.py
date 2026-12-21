#!/usr/bin/env python3
# tool: enumerate the closed row sets U = rows(cols U) of the AG25 25x30 zero pattern, optionally with rows deleted (closure in the subtable: U = {i ∉ drop : c ⊆ Z i}), filtered by must / avoid / within / row count / column count
# in: [--drop 0,18] [--must 1] [--avoid 2] [--within 1,2,4,..] [--card 5 | 3-6] [--ncols 9 | 1-30] [--json out.json] [--rows]   out: 'closed N kept K' + JSON {drop, sets: [[rowmask, colmask], ...]} sorted by rowmask (row lists with --rows)
# by: linux-harvest 2026-12-20 (from w2/pc3a3/census.py, w5/pedcf/cen.py, w5/u1625/census.py)
"""Closed row sets of the AG(2,5) zero pattern (python3 -I; self-contained).

Without --drop these are the row sets of the 360,905 maximal zero rectangles (ag25.blocks()); colmask = their
common zero columns.  With --drop R the deleted rows are ignored: U ranges over the nonempty intersections
∩_{j∈J} {i ∉ R : (i,j) zero} (J ≠ ∅; plus all kept rows if they share a zero column), i.e. the sets that the
scratch scripts called 'closed over rows != 0' (pedcf) or built as a lattice with row 18 removed (u1625 family).
colmask = cols(U) (common zero columns of U); U never contains a dropped row.
Filters: --must (rows all in U), --avoid (rows not in U), --within (U ⊆ these rows), --card / --ncols (exact
value or lo-hi range) for |U| and |cols U|.  Enumeration: DFS over intersections with the 30 column zero-sets
(~4 s for the full table).
"""
import sys, json, argparse

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]                                                        # zero columns of row i
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]  # zero rows of column j


def cols(U):
    c = F30
    for i in range(25):
        if U >> i & 1:
            c &= ZROW[i]
    return c


def closed_sets(drop=()):
    K = F25 & ~sum(1 << i for i in drop)
    seen = set()
    if cols(K):
        seen.add(K)
    st = [K]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V); st.append(V)
    return sorted(seen)


def rng(s):
    if s is None:
        return None
    lo, _, hi = s.partition('-')
    return int(lo), int(hi or lo)


def ilist(s):
    return [int(x) for x in s.split(',') if x] if s else []


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--drop', default='', help='deleted rows, e.g. 0 or 1,18')
    ap.add_argument('--must', default=''); ap.add_argument('--avoid', default='')
    ap.add_argument('--within', default=None, help='U must be a subset of these rows')
    ap.add_argument('--card', help='|U| = n or lo-hi'); ap.add_argument('--ncols', help='|cols U| = n or lo-hi')
    ap.add_argument('--json', help='write {drop, sets}'); ap.add_argument('--rows', action='store_true',
                                                                          help='sets as row lists (+ col lists)')
    a = ap.parse_args()
    drop = ilist(a.drop)
    allU = closed_sets(drop)
    must = sum(1 << i for i in ilist(a.must)); avoid = sum(1 << i for i in ilist(a.avoid))
    within = sum(1 << i for i in ilist(a.within)) if a.within is not None else F25
    card, ncols = rng(a.card), rng(a.ncols)
    out = []
    for U in allU:
        if U & must != must or U & avoid or U & ~within:
            continue
        n = bin(U).count('1')
        if card and not card[0] <= n <= card[1]:
            continue
        c = cols(U)
        if ncols and not ncols[0] <= bin(c).count('1') <= ncols[1]:
            continue
        out.append((U, c))
    print('closed', len(allU), 'kept', len(out), flush=True)
    if a.json:
        sets = [[[i for i in range(25) if U >> i & 1], [j for j in range(30) if c >> j & 1]] for U, c in out] if a.rows \
            else [list(x) for x in out]
        json.dump({'drop': drop, 'sets': sets}, open(a.json, 'w'))
    elif len(out) <= 50:
        for U, c in out:
            print([i for i in range(25) if U >> i & 1], [j for j in range(30) if c >> j & 1])


if __name__ == '__main__':
    main()

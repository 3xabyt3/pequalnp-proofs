#!/usr/bin/env python3
# tool: among the maximal zero blocks of the AG25 25x30 pattern with a given shape (e.g. 6x9 ovals), find the max set of pairwise cell-disjoint blocks (exact clique B&B with greedy-colouring bound) or the max union of K blocks (greedy start + exact bound-pruned DFS, first block fixed by transitivity)
# in: {clique|union} [--shape 6x9] [--k 10] [--time 600] [--first 0]   out: 'clique n' progress then 'EXACT max disjoint ovals n' / 'TIMEOUT best n'; union: 'greedy union of K .. ', 'better u', 'EXACT max union (with block 0 fixed) u' / 'TIMEOUT best u'
# by: linux-harvest-C 2026-12-20 (from w2/a892b.py, w2/a892c.py)
"""search_max_block_family.py  (python3 -I; stdlib only; self-contained)

Blocks = maximal all-zero rectangles of the AG(2,5) pattern, sorted by (-area, (P,L)), filtered to --shape RxC
(|P|=R rows, |L|=C columns; default 6x9 = the 1000 'ovals').
clique: graph on blocks, edge = cell-disjoint; Tomita-style B&B with greedy colouring bound, bitset adjacency; prints
        'avg disjoint degree' first, then each improved clique size.
union:  the K blocks (--k) maximising the number of covered cells: greedy gives the start value, then a DFS taking blocks in
        gain order with bound  covered + sum of the k best gains <= best  and  covered + gain*k <= best, block --first fixed
        (WLOG when the block group is transitive on the shape; check before relying on it).
Both stop after --time seconds.
"""
import sys, time, argparse

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
pc = int.bit_count if hasattr(int, 'bit_count') else (lambda x: bin(x).count('1'))
bits = lambda x: [i for i in range(x.bit_length()) if x >> i & 1]


def cols_of(P):
    c = F30
    for i in bits(P):
        c &= ZROW[i]
    return c


def rows_of(L):
    r = F25
    for j in bits(L):
        r &= ZCOL[j]
    return r


def blocks():
    seen = {F25}; st = [F25]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V); st.append(V)
    bl = []
    for U in seen:
        L = cols_of(U)
        if L and rows_of(L) == U:
            bl.append((U, L))
    bl.sort(key=lambda b: (-pc(b[0]) * pc(b[1]), b))
    return bl


def cells(o):
    pm, lm = o; s = 0
    for p in range(25):
        if pm >> p & 1:
            s |= lm << (30 * p)
    return s


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('mode', choices=['clique', 'union'])
    ap.add_argument('--shape', default='6x9')
    ap.add_argument('--k', type=int, default=10)
    ap.add_argument('--time', type=float, default=600)
    ap.add_argument('--first', type=int, default=0, help='union: index of the fixed first block')
    a = ap.parse_args()
    r, c = (int(t) for t in a.shape.split('x'))
    ov = [b for b in blocks() if pc(b[0]) == r and pc(b[1]) == c]
    C = [cells(o) for o in ov]; N = len(C)
    t0 = time.time(); TL = a.time
    sys.setrecursionlimit(10000)
    if a.mode == 'clique':
        adj = [0] * N
        for i in range(N):
            for j in range(N):
                if i != j and C[i] & C[j] == 0:
                    adj[i] |= 1 << j
        print('avg disjoint degree', sum(pc(x) for x in adj) / N, flush=True)
        best = [0, []]

        def expand(R, P):
            if time.time() - t0 > TL:
                raise TimeoutError
            if P == 0:
                if len(R) > best[0]:
                    best[0] = len(R); best[1] = R[:]; print('clique', len(R), flush=True)
                return
            order = []; Q = P; col = 0
            while Q:
                col += 1; avail = Q
                while avail:
                    v = (avail & -avail).bit_length() - 1
                    avail &= ~adj[v] & ~(1 << v); Q &= ~(1 << v); order.append((v, col))
            for v, cc in reversed(order):
                if len(R) + cc <= best[0]:
                    return
                R.append(v); expand(R, P & adj[v]); R.pop(); P &= ~(1 << v)
        try:
            expand([], (1 << N) - 1); print('EXACT max disjoint ovals', best[0])
        except TimeoutError:
            print('TIMEOUT best', best[0])
    else:
        K = a.k
        U = 0; ch = []
        for k in range(K):
            i = max(range(N), key=lambda i: pc(C[i] & ~U)); ch.append(i); U |= C[i]
        print('greedy union of %d ovals' % K, pc(U), flush=True)
        best = [pc(U)]

        def rec(U, k, start):
            if time.time() - t0 > TL:
                raise TimeoutError
            if k == 0:
                if pc(U) > best[0]:
                    best[0] = pc(U); print('better', best[0], flush=True)
                return
            gains = sorted(((pc(C[i] & ~U), i) for i in range(start, N)), reverse=True)
            if pc(U) + sum(g for g, _ in gains[:k]) <= best[0]:
                return
            for g, i in gains:
                if pc(U) + g * k <= best[0]:
                    break
                rec(U | C[i], k - 1, i + 1)
        try:
            rec(C[a.first], K - 1, 1)
            print('EXACT max union (with block %d fixed)' % a.first, best[0])
        except TimeoutError:
            print('TIMEOUT best', best[0])


if __name__ == '__main__':
    main()

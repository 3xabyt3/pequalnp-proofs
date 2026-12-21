#!/usr/bin/env python3
# tool: local lower-bound search on the AG25 pattern: for every cell (i,j) anneal the boxes through row i / cell (i,j) minimising 2250*sum 1/|rows| + 1000*P_ii(span of box vectors q) + penalties (uncovered zeros of row i, <4 boxes through (i,j), <5 boxes); an upper bound on the local minimum (cost below the threshold => local route fails)
# in: SHARD NSHARDS ITERS [--mode fixed|var] [--b-rows 1,5,10,21] [--pair-rows ..] [--a-rows ..]   out: one line per (i,j) 'i j cand N min C [(rows, cols) ..]' and 'BEST (cost,(i,j))'
# by: linux-harvest-C 2026-12-20 (from w6/sd418/ann.py, w5/pae17/ann.py, w6/b513/ann.py)
"""anneal_local_box_bound.py  (python3 -I; numpy; self-contained, AG(2,5) 25x30 pattern)

q(b)_x = sum over columns k of b of (14 if (x,k) is a zero else -51)  (a 25-vector); P_ii = diagonal entry of the
orthogonal projector onto span{q(A), q(B)} + span{q(S_t)}.   cost = 2250 * sum_boxes 1/|rows(box)|  + 1000 * P_ii + pen.
Pairs (i,j) are the zero cells of rows --pair-rows (default every row not in --b-rows), taken in order; shard SH takes
pairs with index % NSHARDS == SH.  Boxes are the maximal blocks through i (candj: also through j); A = --a-rows box is
added for free when i is in it.
--mode fixed (sd418): exactly 4 boxes through (i,j) (3 + A when i in A), replace-one moves, 3 restarts, T0=200 *0.997,
                      Random(pair index); pen = 400 * uncovered zeros of row i; pairs with i in A, j not in A are skipped.
--mode var   (pae17): 5..13 boxes (--max-boxes) incl. A, >= 4 through (i,j), add / drop / replace moves, 4 restarts,
                      T0=300 *0.996, Random(7*index+1); pen = 400*(unc + max(0,4-nj) + max(0,5-nboxes)).
"""
import sys, math, random, argparse
import numpy as np

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
z = lambda i, j: not (M[i] >> j) & 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
pc = lambda m: bin(m).count('1')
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


def box(rows):
    P = sum(1 << r for r in rows); L = cols_of(P)
    return (rows_of(L), L)


q = lambda b: np.array([sum(14 if z(x, k) else -51 for k in bits(b[1])) for x in range(25)], float)


def Pii(vs, i):
    V = np.array(vs).T
    return (V @ np.linalg.pinv(V))[i, i]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('shard', type=int); ap.add_argument('nshards', type=int); ap.add_argument('iters', type=int)
    ap.add_argument('--mode', default='fixed', choices=['fixed', 'var'])
    ap.add_argument('--b-rows', default='1,5,10,21')
    ap.add_argument('--a-rows', default='0,1,5,6,13,23')
    ap.add_argument('--pair-rows', default='')
    ap.add_argument('--max-boxes', type=int, default=13)
    a = ap.parse_args()
    sh, ns, iters = a.shard, a.nshards, a.iters
    BL = blocks()
    A = box([int(t) for t in a.a_rows.split(',')]); Bb = box([int(t) for t in a.b_rows.split(',')])
    qa, qb = q(A), q(Bb)
    brows = [int(t) for t in a.b_rows.split(',')]
    prow = [int(t) for t in a.pair_rows.split(',')] if a.pair_rows else [i for i in range(25) if i not in brows]
    pairs = [(i, j) for i in prow for j in range(30) if z(i, j)]
    best = (1e9, None)
    for n, (i, j) in enumerate(pairs):
        if n % ns != sh:
            continue
        inA = bool(A[0] >> i & 1)
        if a.mode == 'fixed' and inA and not (A[1] >> j & 1):
            continue
        zrow = sum(1 << k for k in range(30) if z(i, k))
        cand = [b for b in BL if b[0] >> i & 1]
        candj = [b for b in cand if b[1] >> j & 1]
        QC = {}
        def qq(b):
            if b not in QC:
                QC[b] = q(b)
            return QC[b]
        if a.mode == 'fixed':
            cand = candj
            def cost(S):
                boxes = ([A] if inA else []) + S
                cov = 0
                for b in boxes:
                    cov |= b[1]
                unc = pc(zrow & ~cov)
                f = sum(2250 / pc(b[0]) for b in boxes)
                return f + 1000 * Pii([qa, qb] + [qq(b) for b in S], i) + 400 * unc
            k = 3 if inA else 4
            rnd = random.Random(n)
            bestpair = 1e9
            for rep in range(3):
                S = rnd.sample(cand, k); c = cost(S); T = 200.0
                for it in range(iters):
                    S2 = list(S); S2[rnd.randrange(k)] = rnd.choice(cand); c2 = cost(S2)
                    if c2 < c or rnd.random() < math.exp((c - c2) / T):
                        S, c = S2, c2
                    T *= 0.997
                    if c < bestpair:
                        bestpair = c; bS = list(S)
            bb = ([A] if inA else []) + bS
        else:
            base = [A] if inA else []
            maxS = a.max_boxes - len(base)
            def cost(S):
                boxes = base + S
                cov = 0
                for b in boxes:
                    cov |= b[1]
                unc = pc(zrow & ~cov)
                nj = sum(1 for b in boxes if b[1] >> j & 1)
                f = sum(2250 / pc(b[0]) for b in boxes)
                pen = 400 * unc + 400 * max(0, 4 - nj) + 400 * max(0, 5 - len(boxes))
                return f + 1000 * Pii([qa, qb] + [qq(b) for b in S], i) + pen
            rnd = random.Random(n * 7 + 1); bestpair = 1e9; bS = None
            for rep in range(4):
                k = rnd.randint(5 - len(base), maxS)
                S = [rnd.choice(candj) for _ in range(4)] + [rnd.choice(cand) for _ in range(max(0, k - 4))]
                c = cost(S); T = 300.0
                for it in range(iters):
                    S2 = list(S); m = rnd.random()
                    if m < 0.15 and len(S2) < maxS:
                        S2.append(rnd.choice(cand if rnd.random() < .5 else candj))
                    elif m < 0.3 and len(S2) > 1:
                        S2.pop(rnd.randrange(len(S2)))
                    else:
                        S2[rnd.randrange(len(S2))] = rnd.choice(cand if rnd.random() < .5 else candj)
                    c2 = cost(S2)
                    if c2 < c or rnd.random() < math.exp((c - c2) / T):
                        S, c = S2, c2
                    T *= 0.996
                    if c < bestpair:
                        bestpair = c; bS = list(S)
            bb = base + bS
        print('i %d j %d cand %d min %.2f %s%s' % (i, j, len(cand), bestpair, 'n %d ' % len(bb) if a.mode == 'var' else '',
                                                  [(pc(b[0]), pc(b[1])) for b in bb]), flush=True)
        if bestpair < best[0]:
            best = (bestpair, (i, j))
    print('BEST', best, flush=True)


if __name__ == '__main__':
    main()

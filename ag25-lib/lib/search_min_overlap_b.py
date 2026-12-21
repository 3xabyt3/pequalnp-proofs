#!/usr/bin/env python3
# tool: choose K more blocks (on top of fixed base boxes) minimising the overlap excess b = sum_rows [ sum_j max(m_ij-1,0) - max_j max(m_ij-1,0) ] of the cell-multiplicity matrix m (column --ignore-col zeroed): randomized-sample greedy restarts (greedy) or exact pruned DFS with cap (dfs)
# in: {greedy|dfs} [--boxes boxes.txt | --shape 6x9 --avoid-col 0] --base ROWS:COLS ... [--k 8] [--cap C] [--seed 1] [--reps 40] [--sample 250]   out: 'greedy min b over K boxes (+base): b' / 'base b .. boxes N', 'found b .. nodes ..', 'done nodes .. min b found ..'
# by: linux-harvest-C 2026-12-20 (from w5/pc641/greedy.py, w5/pc641/minb.py)
"""search_min_overlap_b.py  (python3 -I; numpy; self-contained AG(2,5) 25x30 pattern)

Cell-multiplicity matrix m (25x30) = sum of the 0/1 matrices of the chosen boxes; b(m) = sum over rows i of
( sum_j max(m_ij-1,0) - max_j max(m_ij-1,0) ), computed with column --ignore-col (default 0) set to 0.
greedy  (greedy.py): --boxes file ('n' then pairs 'rowmask colmask'); the first --nbase boxes (2) are the base, the rest the
        pool.  --reps restarts: first box random, then --pick-1 more, each the argmin of (b, index) over a random
        --sample of the pool (not yet used); prints the min over restarts.
dfs     (minb.py): pool = all maximal blocks of shape --shape (default 6x9) not through --avoid-col; base boxes given as
        --base ROWS:COLS (comma lists, repeatable); DFS over index-increasing K-subsets, prune when b(partial) > --cap;
        prints each improvement 'found b B nodes N' and 'done nodes N min b found B secs S'.  b is monotone in boxes
        added, so the prune is exact: the result is the min b over all K-subsets with b <= cap.
"""
import sys, time, random, argparse
import numpy as np

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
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


def mat(b):
    a = np.zeros((25, 30), np.int32)
    for i in range(25):
        if b[0] >> i & 1:
            for j in range(30):
                if b[1] >> j & 1:
                    a[i, j] = 1
    return a


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('mode', choices=['greedy', 'dfs'])
    ap.add_argument('--boxes'); ap.add_argument('--nbase', type=int, default=2)
    ap.add_argument('--shape', default='6x9'); ap.add_argument('--avoid-col', type=int, default=0)
    ap.add_argument('--base', action='append', default=[])
    ap.add_argument('--k', type=int, default=8); ap.add_argument('--cap', type=int, default=10 ** 9)
    ap.add_argument('--seed', type=int, default=1); ap.add_argument('--reps', type=int, default=40)
    ap.add_argument('--sample', type=int, default=250); ap.add_argument('--ignore-col', type=int, default=0)
    a = ap.parse_args()
    ic = a.ignore_col

    def bval(c):
        m = np.maximum(c - 1, 0)
        if ic >= 0:
            m[:, ic] = 0
        return int((m.sum(1) - m.max(1)).sum())
    if a.mode == 'greedy':
        L = open(a.boxes).read().split()[1:]
        P = [(int(L[2 * k]), int(L[2 * k + 1])) for k in range(len(L) // 2)]
        Ms = [mat(b) for b in P]; base = sum(Ms[:a.nbase]); Ms = Ms[a.nbase:]
        best = 10 ** 9; random.seed(a.seed)
        for rep in range(a.reps):
            c = base.copy(); used = [random.randrange(len(Ms))]; c = c + Ms[used[0]]
            for k in range(a.k - 1):
                cand = min((bval(c + Ms[t]), t) for t in random.sample(range(len(Ms)), a.sample) if t not in used)
                used.append(cand[1]); c = c + Ms[cand[1]]
            best = min(best, bval(c))
        print('greedy min b over %d boxes (+base):' % a.k, best)
    else:
        r, cc = (int(t) for t in a.shape.split('x'))
        S = [b for b in blocks() if pc(b[0]) == r and pc(b[1]) == cc and not (a.avoid_col >= 0 and b[1] >> a.avoid_col & 1)]
        Ms = [mat(b) for b in S]
        base = np.zeros((25, 30), np.int32)
        for s in a.base:
            rr, _, c2 = s.partition(':')
            base += mat((sum(1 << int(t) for t in rr.split(',')), sum(1 << int(t) for t in c2.split(','))))
        K = a.k; CAP = a.cap
        print('base b', bval(base), 'boxes', len(S)); sys.stdout.flush()
        best = [10 ** 9]; nodes = [0]; T = time.time()
        sys.setrecursionlimit(10000)

        def dfs(start, cnt, k):
            nodes[0] += 1
            if k == K:
                bb = bval(cnt)
                if bb < best[0]:
                    best[0] = bb; print('found b', bb, 'nodes', nodes[0]); sys.stdout.flush()
                return
            for t in range(start, len(S) - (K - k) + 1):
                c2 = cnt + Ms[t]
                if bval(c2) <= CAP:
                    dfs(t + 1, c2, k + 1)
        dfs(0, base, 0)
        print('done nodes', nodes[0], 'min b found', best[0] if best[0] < 10 ** 9 else 'NONE <= CAP', 'secs', int(time.time() - T))


if __name__ == '__main__':
    main()

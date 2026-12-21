#!/usr/bin/env python3
# tool: exhaustive DFS over row sets: with integer cell weights W = floor(scale*w) from an LP json (row 18 zeroed), verify that EVERY rectangle (row set S with common zero columns E, |E| = nc, 45 <= |S\{18}|*nc <= 50) has weight load <= cap, where cap = max load over the maximal blocks in that area window; reports node counts per nc
# in: LP.json {cells:[[i,j]..], w:[..], pack:[[rows]..]} [--scale 1e4] [--order desc|asc|rSEED|last18|18first] [--ncs 5,7,9|1-30] [--window 45 50] [--drop-row 18] [--live-bound] [--out wint.json]   out: 'scale s d cap b margin m', one 'nc True|False nodes' per nc, 'total N' (False = a rectangle exceeds cap)
# by: linux-harvest-C 2026-12-20 (from w5/u2ed8/exp12.py, exp6.py)
"""check_weight_load_dfs.py  (python3 -I; stdlib only; self-contained AG(2,5) 25x30 pattern)

Weights: W[i][j] = floor(scale * w + 1e-9) for the LP cells (zero cells of the pattern).  T = W with row --drop-row zeroed.
cap (= 'd') = max over all maximal blocks (P,L) with window lo <= |P \\ {drop}| * |L| <= hi of sum T over the block cells;
b = max W; margin = min over pack sets H of (W-weight of LP cells outside the block of H) - (10*cap + b).
Then for each nc the DFS decides, branching on rows in --order (include: E &= zero cols of the row; exclude: a column
set avoiding the row), whether some row set S with exactly nc common zero columns, lo' <= |S\\{drop}| <= hi' (lo' = ceil(lo/nc),
hi' = hi//nc) carries load > cap; bounds: suffix row weights, and (--live-bound) the rows still able to keep nc columns.
Returns True for 'no violating rectangle'.  --out writes {W, d, b}.
The column-side DFS variants (exp5/exp7) are not ported.
"""
import sys, json, math, argparse, random

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F = (1 << 30) - 1
F25 = (1 << 25) - 1
Z = [(~m) & F for m in M]
MM = [m & F for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
pc = lambda x: bin(x).count('1')


def colm(S):
    c = F
    for i in S:
        c &= Z[i]
    return c


def blocks():
    seen = {F25}; st = [F25]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V); st.append(V)
    out = []
    for U in seen:
        L = colm([i for i in range(25) if U >> i & 1])
        if L:
            r = F25
            for j in range(30):
                if L >> j & 1:
                    r &= ZCOL[j]
            if r == U:
                out.append((U, L))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('lp')
    ap.add_argument('--scale', type=float, default=1e4)
    ap.add_argument('--order', default='desc')
    ap.add_argument('--ncs', default='5,7,9')
    ap.add_argument('--window', type=int, nargs=2, default=[45, 50])
    ap.add_argument('--drop-row', type=int, default=18)
    ap.add_argument('--live-bound', action='store_true')
    ap.add_argument('--out')
    a = ap.parse_args()
    sys.setrecursionlimit(10000)
    D = a.drop_row; WL, WH = a.window
    d = json.load(open(a.lp))
    s = a.scale
    W = [[0] * 30 for _ in range(25)]
    for (i, j), x in zip(d['cells'], d['w']):
        W[i][j] = int(math.floor(s * x + 1e-9))
    T = [[0 if i == D else W[i][j] for j in range(30)] for i in range(25)]
    mx = 0
    for pm, lm in blocks():
        Sp = [i for i in range(25) if pm >> i & 1 and i != D]
        nc = pc(lm)
        if WL <= len(Sp) * nc <= WH:
            mx = max(mx, sum(T[i][j] for i in Sp for j in range(30) if lm >> j & 1))
    bb = max(max(r) for r in W)
    Dc = set(map(tuple, d['cells']))
    def fH(H):
        c = colm(H); return {(i, j) for i in H for j in range(30) if c >> j & 1 and i != D}
    marg = min(sum(W[i][j] for (i, j) in Dc if (i, j) not in fH(H)) - (10 * mx + bb) for H in d['pack']) if d.get('pack') else None
    print('scale', s, 'd', mx, 'b', bb, 'margin', marg)
    if a.out:
        json.dump({'W': W, 'd': mx, 'b': bb}, open(a.out, 'w'))
    tot = [sum(T[i]) for i in range(25)]
    order = sorted(range(25), key=lambda i: (-tot[i], i))
    o = a.order
    if o == 'asc':
        order = order[::-1]
    elif o.startswith('r'):
        random.seed(int(o[1:])); random.shuffle(order)
    elif o == 'last18':
        order = [i for i in order if i != D] + [D]
    elif o == '18first':
        order = [D] + [i for i in order if i != D]
    R = [[sum(T[i][j] for i in order[k:]) for j in range(30)] for k in range(26)]
    cap = mx
    if '-' in a.ncs:
        lo_, hi_ = a.ncs.split('-'); ncs = range(int(lo_), int(hi_) + 1)
    else:
        ncs = [int(t) for t in a.ncs.split(',')]

    def run(nc):
        lo = max(1, -(-WL // nc)); hi = WH // nc
        cnt = [0]
        def dfs(k, E, S, X, n, u):
            cnt[0] += 1
            if n > hi or u < lo:
                return True
            if k == 25:
                if pc(E) != nc:
                    return True
                return sum(S[j] for j in range(30) if E >> j & 1) <= cap
            if pc(E) < nc:
                return True
            if a.live_bound:
                live = [i for i in order[k:] if pc(E & Z[i]) >= nc]
                if n + sum(1 for i in live if i != D) < lo:
                    return True
                if sum(S[j] + sum(T[i][j] for i in live) for j in range(30) if E >> j & 1) <= cap:
                    return True
            if sum(S[j] + R[k][j] for j in range(30) if E >> j & 1) <= cap:
                return True
            r = order[k]; ok = True
            E2 = E & Z[r]
            if not any(E2 & x == 0 for x in X):
                ok = dfs(k + 1, E2, [S[j] + T[r][j] for j in range(30)], X, n + (r != D), u) and ok
            if not ok:
                return False
            if E & MM[r] != 0:
                ok = dfs(k + 1, E, S, [MM[r]] + X, n, u - (r != D))
            return ok
        r = dfs(0, F, [0] * 30, [], 0, 24)
        return r, cnt[0]
    totn = 0
    for nc in ncs:
        r, c = run(nc); totn += c; print(nc, r, c, flush=True)
    print('total', totn)


if __name__ == '__main__':
    main()

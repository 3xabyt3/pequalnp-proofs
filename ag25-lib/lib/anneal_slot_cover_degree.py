#!/usr/bin/env python3
# tool: AG25 refutation search: simulated annealing for K closed boxes (each in its slot's shape class, all <= --max-cols columns) that, with the fixed boxes, cover every zero cell and give every row and column degree >= --deg; score = uncovered cells + W * degree deficit; 0 = a counterexample (printed as JSON rows lists)
# in: --fixed 'R;R' (row sets, closed boxes) --K 12 --slot 'rmin,rmax,cmin,cmax' (repeatable, first slots) --max-cols 12 --deg 3 --W 2 --time 300 --seed 1 --min-cells 10 --out FILE   out: 'best <score> unc <u> def <d> it <n>' lines, 'FOUND' + JSON {rows: [...]} on score 0
# by: w6 2026-12-21 (04ccf931cebf: a + box{0,3,10} + s 4x12 + p >= 5 rows + 10, all <= 12 cols, degrees >= 3)
"""Slots: the first len(--slot) boxes are restricted to their shape class (rows in [rmin,rmax], cols in [cmin,cmax]);
the rest to the free class (any closed box with <= --max-cols columns and >= --min-cells residual cells).
Move: pick a slot; with prob 0.8 pick a random uncovered (or degree-deficient-row) cell and a random class box through it,
else a random class box; Metropolis acceptance at temperature T0 * decay^it, restarts every --restart moves.
Boxes are closed row sets (maximal zero rectangles) of the 25x30 AG25 table; cells are bits 30*i+j of a Python int.
"""
import sys, argparse, random, math, time, json
import numpy as np

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]


def cols(U):
    c = F30
    for i in range(25):
        if U >> i & 1:
            c &= ZROW[i]
    return c


def closed_sets():
    K = F25; seen = set(); st = [K]
    if cols(K): seen.add(K)
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V); st.append(V)
    return sorted(seen)


def cellmask(U, L):
    m = 0
    for i in range(25):
        if U >> i & 1:
            m |= L << (30 * i)
    return m


def pc(x): return bin(x).count('1')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed', default='')
    ap.add_argument('--K', type=int, default=12)
    ap.add_argument('--slot', action='append', default=[])
    ap.add_argument('--max-cols', type=int, default=30)
    ap.add_argument('--deg', type=int, default=3)
    ap.add_argument('--W', type=float, default=2.0)
    ap.add_argument('--time', type=float, default=300)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--min-cells', type=int, default=10)
    ap.add_argument('--T0', type=float, default=4.0)
    ap.add_argument('--decay', type=float, default=0.99995)
    ap.add_argument('--restart', type=int, default=200000)
    ap.add_argument('--out', default='')
    a = ap.parse_args()
    rnd = random.Random(a.seed)
    fixed = [sum(1 << int(x) for x in s.split(',')) for s in a.fixed.split(';') if s]
    Z = 0
    for i in range(25): Z |= ZROW[i] << (30 * i)
    cov = 0
    rfix = [0] * 25; cfix = [0] * 30
    for f in fixed:
        L = cols(f); cov |= cellmask(f, L)
        for i in range(25):
            if f >> i & 1: rfix[i] += 1
        for j in range(30):
            if L >> j & 1: cfix[j] += 1
    E = Z & ~cov
    rneed = [max(0, a.deg - rfix[i]) for i in range(25)]; cneed = [max(0, a.deg - cfix[j]) for j in range(30)]
    sets = [u for u in closed_sets() if pc(cols(u)) <= a.max_cols]
    BR, BC, BM = [], [], []
    for u in sets:
        L = cols(u); BR.append(u); BC.append(L); BM.append(cellmask(u, L))
    nb = len(sets)
    nr = np.array([pc(u) for u in BR]); ncl = np.array([pc(L) for L in BC]); ne = np.array([pc(m & E) for m in BM])
    classes = []
    for s in a.slot:
        r0, r1, c0, c1 = [int(x) for x in s.split(',')]
        classes.append(np.flatnonzero((nr >= r0) & (nr <= r1) & (ncl >= c0) & (ncl <= c1)))
    free = np.flatnonzero(ne >= a.min_cells)
    slotcls = classes + [free] * (a.K - len(classes))
    print('boxes', nb, 'E', pc(E), 'classes', [len(c) for c in classes], 'free', len(free), flush=True)
    # per-cell incidence for each class (cell -> array of class members containing it)
    Ecells = [k for k in range(750) if E >> k & 1]
    def inc_for(cl):
        d = {}
        Rb = ((np.array([BR[b] for b in cl], dtype=np.int64)[:, None] >> np.arange(25)) & 1).astype(bool)
        Cb = ((np.array([BC[b] for b in cl], dtype=np.int64)[:, None] >> np.arange(30)) & 1).astype(bool)
        for k in Ecells:
            i, j = divmod(k, 30); d[k] = cl[Rb[:, i] & Cb[:, j]]
        rowd = {i: cl[Rb[:, i]] for i in range(25)}; cold = {j: cl[Cb[:, j]] for j in range(30)}
        return d, rowd, cold
    incs = {}
    for cl in classes + [free]:
        key = id(cl); incs[key] = inc_for(cl)
    slotinc = [incs[id(c)] for c in slotcls]

    def score(sel):
        u = 0; rd = rfix[:]; cd = cfix[:]
        for b in sel:
            u |= BM[b]; U = BR[b]; L = BC[b]
            for i in range(25):
                if U >> i & 1: rd[i] += 1
            for j in range(30):
                if L >> j & 1: cd[j] += 1
        unc = E & ~u
        de = sum(max(0, a.deg - rd[i]) for i in range(25)) + sum(max(0, a.deg - cd[j]) for j in range(30))
        return pc(unc) + a.W * de, unc, rd, cd, pc(unc), de

    t0 = time.time(); best = None; it = 0
    while time.time() - t0 < a.time:
        sel = [int(rnd.choice(c)) for c in slotcls]
        cur, unc, rd, cd, u_, d_ = score(sel); T = a.T0
        for k in range(a.restart):
            it += 1; s = rnd.randrange(a.K); d, rowd, cold = slotinc[s]
            r = rnd.random()
            if r < 0.6 and unc:
                bits = []
                x = unc
                while x and len(bits) < 40:
                    lb = x & -x; bits.append(lb.bit_length() - 1); x ^= lb
                arr = d[rnd.choice(bits)]
                if not len(arr): continue
                nbx = int(arr[rnd.randrange(len(arr))])
            elif r < 0.85:
                low = [i for i in range(25) if rd[i] < a.deg]; lowc = [j for j in range(30) if cd[j] < a.deg]
                if low and (not lowc or rnd.random() < 0.5): arr = rowd[rnd.choice(low)]
                elif lowc: arr = cold[rnd.choice(lowc)]
                else: arr = slotcls[s]
                if not len(arr): continue
                nbx = int(arr[rnd.randrange(len(arr))])
            else:
                nbx = int(rnd.choice(slotcls[s]))
            old = sel[s]; sel[s] = nbx
            new, unc2, rd2, cd2, u2, d2 = score(sel)
            if new <= cur or rnd.random() < math.exp((cur - new) / T):
                cur, unc, rd, cd, u_, d_ = new, unc2, rd2, cd2, u2, d2
                if best is None or cur < best[0]:
                    best = (cur, list(sel), u_, d_)
                    print('best %.1f unc %d def %d it %d %.0fs' % (cur, u_, d_, it, time.time() - t0), flush=True)
                    if cur == 0:
                        rows = [[i for i in range(25) if BR[b] >> i & 1] for b in sel]
                        print('FOUND', json.dumps({'rows': rows}), flush=True)
                        if a.out: json.dump({'rows': rows, 'fixed': a.fixed}, open(a.out, 'w'))
                        return 0
            else:
                sel[s] = old
            T = max(0.05, T * a.decay)
            if time.time() - t0 > a.time: break
    print('done best %.1f unc %d def %d it %d' % (best[0], best[2], best[3], it), flush=True)
    return 1


if __name__ == '__main__':
    sys.exit(main())

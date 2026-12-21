#!/usr/bin/env python3
# tool: per-P weight-table LP with exact cutting planes: max sum w - g_w(P) over w >= 0 on supp(a) s.t. g_w(Q) <= cap for EVERY closed row set Q with g_a(Q) <= s, separated exactly by a pruned DFS over all row sets (3-chunk lookup tables); optional group margin LP (max t s.t. sum w - g_w(P_k) >= t for all P_k of a group)
# in: --a a.npy (25x30 int weights) --census census.json ([[Pmask, s], ...]) --k 0,1,2 | --group lo hi  [--cap 2900] [--warm x_0.npy] [--zero Z.npy] [--outdir x] [--lp-method highs-ipm|highs|highs-ds]   out: 'k Pmask s LP v pool n sec t' per P (saves x/x_<k>.npy), 'GROUP lo hi max-min margin LP v'
# by: linux-harvest-A 2026-12-20 (from w2/pf170/lp.py, w2/pf170/group.py)
"""Weighted-table cutting-plane LP (python3 -I; stdlib + numpy + scipy).

Setting: a table a (25x30, a_ij > 0 on the support) of integer weights (the statement's table), g_w(Q) = sum_{i in Q,
j in cols(Q)} w_ij for a row set Q (a box Q x cols(Q); cols(Q) = common zero columns).  For one census row (P, s) the
piece is refuted when  max sum_ij w_ij - g_w(P)  over  w >= 0 supported on supp(a)  with
        g_w(Q) <= cap  for all Q with 0 not in Q, nonempty cols(Q), g_a(Q) <= s
exceeds the threshold.  The constraint set is huge, so the LP is solved by cutting planes; separation is EXACT:
a DFS over the rows 1..24 keeping only branches whose weight upper bound (current rows' load + the load of all
rows still to come) exceeds cap + eps, with 1024-entry lookup tables per row and 10-column chunk.
--k i,j,..  census rows to solve (pools of cuts are shared per s);  --group LO HI  maximises the common margin t
over census rows LO..HI-1  (t <= sum w - g_w(P_k) for every k of the group; group.py).
Saves x/x_<k>.npy (the optimal w over supp(a)).  --zero Z.npy overrides the zero mask (default: the AG25 table).
"""
import sys, os, json, time, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]


class Model:
    def __init__(self, a, Z, cap, method='highs-ipm'):
        self.a = a; self.cap = cap; self.method = method
        self.cells = [(i, j) for i in range(25) for j in range(30) if a[i, j] > 0]
        self.cid = {c: k for k, c in enumerate(self.cells)}; self.n = len(self.cells)
        self.colmask = [sum(1 << j for j in range(30) if Z[i, j]) for i in range(25)]
        self.TA = self.tables(a.astype(float))

    @staticmethod
    def tables(Wm):
        T = []
        for i in range(25):
            t = []
            for ch in range(3):
                v = Wm[i, 10 * ch:10 * ch + 10]; tt = np.zeros(1024)
                for m in range(1024):
                    tt[m] = sum(v[b] for b in range(10) if m >> b & 1)
                t.append(tt.tolist())
            T.append(t)
        return T

    @staticmethod
    def ld(T, i, L):
        t = T[i]
        return t[0][L & 1023] + t[1][(L >> 10) & 1023] + t[2][L >> 20]

    def separate(self, Wm, s, eps=1e-6, kmax=3000):
        TW = self.tables(Wm); out = []; cap = self.cap; colmask = self.colmask; TA = self.TA; ld = self.ld

        def rec(i, P, L):
            if i == 25:
                if P:
                    wl = sum(ld(TW, r, L) for r in P)
                    if wl > cap + eps and sum(ld(TA, r, L) for r in P) <= s:
                        out.append((wl, tuple(P), L))
                return
            wl = sum(ld(TW, r, L) for r in P) + sum(ld(TW, r, L) for r in range(i, 25))
            if wl <= cap + eps:
                return
            rec(i + 1, P, L)
            L2 = L & colmask[i]
            if L2:
                rec(i + 1, P + [i], L2)
        rec(1, [], (1 << 30) - 1)
        out.sort(reverse=True)
        return out[:kmax], (max(o[0] for o in out) if out else None)

    def qrow(self, P, L):
        v = np.zeros(self.n)
        for i in P:
            for j in range(30):
                if L >> j & 1 and (i, j) in self.cid:
                    v[self.cid[(i, j)]] = 1
        return v

    def colsof(self, P):
        L = (1 << 30) - 1
        for i in P:
            L &= self.colmask[i]
        return L

    def W(self, x):
        W = np.zeros((25, 30))
        for k, (i, j) in enumerate(self.cells):
            W[i, j] = x[k]
        return W

    def solve(self, Pbits, s, pool):
        P = [i for i in range(25) if Pbits >> i & 1]; LP = self.colsof(P)
        obj = np.ones(self.n) - self.qrow(P, LP)
        while True:
            A = sp.csr_matrix(np.array([self.qrow(q, L) for q, L in pool])) if pool else None
            r = linprog(-obj, A_ub=A, b_ub=np.full(len(pool), float(self.cap)), bounds=(0, None), method=self.method)
            if r.status != 0:
                return None, r.status, pool
            viol, mx = self.separate(self.W(r.x), s)
            print('  round: LP %.4f pool %d violated %d' % (-r.fun, len(pool), len(viol)), flush=True)
            if not viol:
                return r.x, -r.fun, pool
            seen = set(pool); pool += [(q, L) for _, q, L in viol if (q, L) not in seen]

    def group(self, Pbits_list, s):
        pool = [(tuple([i]), self.colmask[i]) for i in range(1, 25)]
        Pinc = np.array([self.qrow([i for i in range(25) if pb >> i & 1], self.colsof([i for i in range(25) if pb >> i & 1])) for pb in Pbits_list])
        n = self.n; t0 = time.time()
        while True:
            A1 = sp.csr_matrix(np.hstack([np.array([self.qrow(q, L) for q, L in pool]), np.zeros((len(pool), 1))]))
            A2 = sp.csr_matrix(np.hstack([-(1 - Pinc), np.ones((len(Pbits_list), 1))]))
            c = np.zeros(n + 1); c[-1] = -1
            r = linprog(c, A_ub=sp.vstack([A1, A2]), b_ub=np.concatenate([np.full(len(pool), float(self.cap)), np.zeros(len(Pbits_list))]),
                        bounds=[(0, None)] * n + [(None, None)], method=self.method)
            viol, mx = self.separate(self.W(r.x[:n]), s)
            print('t', round(-r.fun, 1), 'pool', len(pool), 'viol', len(viol), round(time.time() - t0), flush=True)
            if not viol:
                return -r.fun, r.x[:n]
            seen = set(pool); pool += [(q, L) for _, q, L in viol if (q, L) not in seen]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0], formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--a', required=True)
    ap.add_argument('--census', required=True)
    ap.add_argument('--k', help='comma-separated census indices')
    ap.add_argument('--group', nargs=2, type=int, metavar=('LO', 'HI'))
    ap.add_argument('--cap', type=int, default=2900)
    ap.add_argument('--zero', help='npy 25x30 bool zero mask (default: the AG25 table)')
    ap.add_argument('--outdir', default='x')
    ap.add_argument('--warm', help='x_<k>.npy of an earlier solution (same a): seed the cut pool with the cuts tight there (cap-1e-3), skipping the slow cold rounds')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method: highs-ipm (default since 2026-12-21, IPX + crossover = basic x and exact duals), highs (old default), highs-ds')
    a = ap.parse_args()
    A = np.load(a.a)
    Z = np.load(a.zero) if a.zero else np.array([[(M[i] >> j) & 1 == 0 for j in range(30)] for i in range(25)])
    cen = json.load(open(a.census))
    md = Model(A, Z, a.cap, a.lp_method)
    if a.group:
        lo, hi = a.group
        s = cen[lo][1]
        assert all(cen[k][1] == s for k in range(lo, hi)), 'group needs one s'
        v, x = md.group([cen[k][0] for k in range(lo, hi)], s)
        print('GROUP', lo, hi - 1, 'max-min margin LP', v)
        return 0
    os.makedirs(a.outdir, exist_ok=True)
    pools = {}
    for k in [int(x) for x in a.k.split(',')]:
        Pb, s = cen[k]; t = time.time()
        pool = pools.setdefault(s, [(tuple([i]), md.colmask[i]) for i in range(1, 25)])
        if a.warm:
            md.cap = a.cap - 1e-3
            tight, _ = md.separate(md.W(np.load(a.warm)), s, eps=0.0, kmax=100000)
            md.cap = a.cap
            seen = set(pool); pool += [(q, L) for _, q, L in tight if (q, L) not in seen]
        x, v, pool = md.solve(Pb, s, pool); pools[s] = pool
        print(k, Pb, s, 'LP', v, 'pool', len(pool), 'sec', round(time.time() - t, 1), flush=True)
        if x is not None:
            np.save(os.path.join(a.outdir, 'x_%d.npy' % k), x)
    return 0


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
# tool: search r-term <=2-valued product representations of sgn on S_n: sgn(sigma) = sum_u c_u * lam_u^|sigma cap B_u| (count form of a two-valued term); outer annealing over the masks B_u, inner variable projection (c by linear least squares, lam by scipy least_squares from several starts incl. 0 and -1); prints FOUND with masks/lam/c when the residual is ~0 (then verify exactly by hand)
# in: n r [--seeds S] [--steps T] [--temp X]   out: 'FOUND n r ...' / 'BEST n r seed residual' / 'DONE'
# by: w2 2026-12-28 (58a39e9e34da)
import sys, itertools, argparse, random
import numpy as np
from scipy.optimize import least_squares

ap = argparse.ArgumentParser()
ap.add_argument('n', type=int); ap.add_argument('r', type=int)
ap.add_argument('--seeds', type=int, default=5); ap.add_argument('--steps', type=int, default=2000)
ap.add_argument('--temp', type=float, default=0.05); ap.add_argument('--seed0', type=int, default=0)
a = ap.parse_args(); n, r = a.n, a.r
P = list(itertools.permutations(range(n)))
SG = np.array([(-1) ** sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j]) for p in P], float)
INC = np.zeros((len(P), n * n))
for s, p in enumerate(P):
    INC[s, [p[i] * n + i for i in range(n)]] = 1


def design(K, lam):
    return np.stack([np.where(K[:, u] == 0, 1.0, np.abs(lam[u]) ** K[:, u] * np.sign(lam[u]) ** K[:, u]) for u in range(r)], 1)


def proj_res(lam, K):
    A = design(K, lam)
    c, *_ = np.linalg.lstsq(A, SG, rcond=None)
    return SG - A @ c


STARTS = [-1.0, 0.0, 2.0, -2.0, 0.5, -0.5, 3.0]


def fit(M, rng, tries=3):
    K = INC @ M.T
    best = (1e9, None)
    for _ in range(tries):
        lam0 = np.array([rng.choice(STARTS) + 0.1 * rng.gauss(0, 1) for _ in range(r)])
        try:
            sol = least_squares(proj_res, lam0, args=(K,), max_nfev=200)
        except Exception:
            continue
        v = float(sol.fun @ sol.fun)
        if v < best[0]:
            best = (v, sol.x)
    return best


for sd in range(a.seed0, a.seed0 + a.seeds):
    rng = random.Random(sd)
    M = np.array([[float(rng.random() < 0.5) for _ in range(n * n)] for _ in range(r)])
    cur, lam = fit(M, rng); bestv = cur
    for t in range(a.steps):
        u = rng.randrange(r); c_ = rng.randrange(n * n)
        M[u, c_] = 1 - M[u, c_]
        nv, nl = fit(M, rng, tries=2)
        if nv <= cur or rng.random() < np.exp(-(nv - cur) / a.temp):
            cur, lam = nv, nl
        else:
            M[u, c_] = 1 - M[u, c_]
        bestv = min(bestv, cur)
        if cur < 1e-10:
            K = INC @ M.T; A = design(K, lam); c, *_ = np.linalg.lstsq(A, SG, rcond=None)
            print('FOUND', n, r, 'seed', sd, 'step', t, 'masks', ' '.join(''.join(str(int(x)) for x in M[u]) for u in range(r)),
                  'lam', np.round(lam, 6).tolist(), 'c', np.round(c, 6).tolist(), flush=True)
            break
    print('BEST', n, r, 'seed', sd, 'residual %.5f' % bestv, flush=True)
print('DONE', flush=True)

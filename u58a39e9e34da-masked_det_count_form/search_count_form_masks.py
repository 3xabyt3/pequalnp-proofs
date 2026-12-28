#!/usr/bin/env python3
# tool: local search for COUNT-FORM representations of sgn on S_n: q cell masks B_1..B_q with sgn(sigma) = sum_w G_w(|sigma cap B_w|) (G_w arbitrary); residual = distance of sgn to the span of the level indicators (exact rational re-check of any zero); m(n) = least q bounds R_2(n) <= (n+1) m(n) (masked-det s=2, every <=2-valued product term is c*lam^|sigma cap B|)
# in: n q [--seeds S] [--steps T] [--seed0 K]   out: stdout 'FOUND n q masks ...' (exact check passed) per hit, 'BEST n q residual' per seed, 'DONE'
# by: w2 2026-12-28 (58a39e9e34da); --pm (w2 12-28): sign-type terms only, sgn = sum_w c_w (-1)^|sigma cap B_w| (R_pm(4) = 4 found)
import sys, itertools, argparse, random
import numpy as np
from fractions import Fraction as Fr

ap = argparse.ArgumentParser()
ap.add_argument('n', type=int); ap.add_argument('q', type=int)
ap.add_argument('--seeds', type=int, default=20); ap.add_argument('--steps', type=int, default=3000)
ap.add_argument('--seed0', type=int, default=0); ap.add_argument('--pm', action='store_true', help='one column (-1)^|sigma cap B_w| per mask (sign-type terms only, no constant): R_pm(n) search'); ap.add_argument('--temp', type=float, default=0.02)
a = ap.parse_args()
n, q = a.n, a.q
P = list(itertools.permutations(range(n)))
SG = np.array([(-1) ** sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j]) for p in P], float)
# cell index of (row sigma(i), col i)
CELL = np.array([[p[i] * n + i for i in range(n)] for p in P])
INC = np.zeros((len(P), n * n));
for s in range(len(P)):
    INC[s, CELL[s]] = 1.0


def columns(M):
    # M: q x n^2 0/1; level indicators (levels 1..n of each mask) + constant
    K = INC @ M.T  # perms x q
    if a.pm:
        return np.array([(-1.0) ** K[:, w] for w in range(q)]).T
    cols = [np.ones(len(P))]
    for w in range(q):
        for l in range(1, n + 1):
            v = (K[:, w] == l).astype(float)
            if v.any():
                cols.append(v)
    return np.array(cols).T


def resid(M):
    A = columns(M)
    x, *_ = np.linalg.lstsq(A, SG, rcond=None)
    r = SG - A @ x
    return float(r @ r)


def exact_ok(M):
    A = columns(M)
    rows = [[Fr(int(v)) for v in A[s]] + [Fr(int(SG[s]))] for s in range(len(P))]
    nc = A.shape[1]; r = 0
    for c in range(nc):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = 1 / rows[r][c]; rows[r] = [x * inv for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return all(rows[i][nc] == 0 for i in range(r, len(rows)))


for sd in range(a.seed0, a.seed0 + a.seeds):
    rng = random.Random(sd)
    M = np.array([[rng.random() < 0.5 for _ in range(n * n)] for _ in range(q)], float)
    cur = resid(M); best = cur
    for t in range(a.steps):
        w = rng.randrange(q); c = rng.randrange(n * n)
        M[w, c] = 1 - M[w, c]
        nv = resid(M)
        if nv <= cur + 1e-12 or rng.random() < np.exp(-(nv - cur) / max(a.temp, 1e-9)):
            cur = nv
        else:
            M[w, c] = 1 - M[w, c]
        best = min(best, cur)
        if cur < 1e-9:
            if exact_ok(M):
                masks = [''.join(str(int(v)) for v in M[w]) for w in range(q)]
                print('FOUND', n, q, 'seed', sd, 'step', t, 'masks', ' '.join(masks), 'levels', columns(M).shape[1] - 1, flush=True)
                break
    print('BEST', n, q, 'seed', sd, 'residual %.4f' % best, flush=True)
print('DONE', flush=True)

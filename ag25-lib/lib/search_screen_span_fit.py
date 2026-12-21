#!/usr/bin/env python3
# tool: P,Q-free annealing for 3-wide opposite screen layouts (Fable lemma L1, a17b0bdc7229): unknowns A,B sides
#       (N,u,v,a,b,h) + x,y only (78 ints); for each colour c, U_c = span{alpha(w)(x)beta(w): w wrong for c, |w|<=MAXL,
#       <=1 blank}; score = sum_c #{clean w, |w|<=MAXL : Phi(w) in U_c} (+ penalties: u v^T = 0 on a side, det pattern).
#       Score 0 <=> some C_c (ignoring rank <= 2) kills all wrong words and no clean word (exact mod 2^31-1).
# in: --pA 110 --pB 001 [--sA xxx --sB xxx] [--maxl 3] [--secs 600] [--seed 1] [--blankT 1] [--rev 1] [--out best.json]
# out: 'best k' lines, final best JSON (search3c witness format without P/Q) + per-colour failing clean words.
# by: w5 2026-12-21
import argparse, json, random, time, sys, itertools
import numpy as np

ap = argparse.ArgumentParser()
ap.add_argument('--pA', required=True); ap.add_argument('--pB', required=True)
ap.add_argument('--sA', default='xxx'); ap.add_argument('--sB', default='xxx')
ap.add_argument('--maxl', type=int, default=3); ap.add_argument('--secs', type=float, default=600)
ap.add_argument('--seed', type=int, default=1); ap.add_argument('--blankT', type=int, default=1)
ap.add_argument('--rev', type=int, default=1); ap.add_argument('--iters', type=int, default=20000)
ap.add_argument('--T0', type=float, default=1.5); ap.add_argument('--TMIN', type=float, default=0.15)
ap.add_argument('--detw', type=int, default=5); ap.add_argument('--out', default='')
a = ap.parse_args()
rng = random.Random(a.seed)
PR = 2147483647
pA = [ch in 'T1' for ch in a.pA]; pB = [ch in 'T1' for ch in a.pB]
sA = a.sA; sB = a.sB
letters = [(None, False), (None, True)] + [(c, b) for c in range(3) for b in (False, True)]
words = [w for L in range(a.maxl + 1) for w in itertools.product(range(8), repeat=L)
         if sum(1 for e in w if letters[e][0] is None) <= 1]
NWD = len(words)
_all = [w for L in range(a.maxl + 1) for w in itertools.product(range(8), repeat=L)]
KEEP = np.array([sum(1 for e in w if letters[e][0] is None) <= 1 for w in _all])
clean = np.array([[all(letters[e][1] or letters[e][0] == c for e in w) for w in words] for c in range(3)])

def side_mats(s, p):
    N = s[0:9].reshape(3, 3); u = s[9:12]; v = s[12:15]
    M = np.zeros((8, 3, 3), dtype=np.int64)
    M[0] = N; M[1] = N + np.outer(u, v)
    for c in range(3):
        ac = s[15 + 7 * c:18 + 7 * c]; bc = s[18 + 7 * c:21 + 7 * c]; h = s[21 + 7 * c]
        F = N + np.outer(ac, bc); M[2 + 2 * c] = F
        M[3 + 2 * c] = F + (np.outer(u, v + h * bc) if p[c] else np.outer(u + h * ac, v))
    return M

def det3(M):
    return int(round(np.linalg.det(M.astype(float))))

def score(prm):
    sa = prm[0:36]; sb = prm[36:72]; x = prm[72:75]; y = prm[75:78]
    MA = side_mats(sa, pA); MB = side_mats(sb, pB)
    pen = 0
    if a.blankT:
        if not np.any(np.outer(sa[9:12], sa[12:15])): pen += a.detw
        if not np.any(np.outer(sb[9:12], sb[12:15])): pen += a.detw
    for c in range(3):
        for M, s in ((MA, sA), (MB, sB)):
            if s[c] in 'xX': continue
            d = det3(M[3 + 2 * c])
            if (s[c] in '1T') != (d == 0): pen += a.detw
    # alpha(w) = M(w_n)..M(w_1) x ; beta(w) = B(w_1)..B(w_n) y (rev=1); layers in lexicographic tuple order
    al = [x[None, :]]; be = [y[None, :]]
    for L in range(1, a.maxl + 1):
        al.append(np.einsum('eij,wj->wei', MA, al[-1]).reshape(-1, 3))
        if a.rev: be.append(np.einsum('eij,wj->ewi', MB, be[-1]).reshape(-1, 3))
        else: be.append(np.einsum('eij,wj->wei', MB, be[-1]).reshape(-1, 3))
    AL = np.concatenate(al)[KEEP]; BE = np.concatenate(be)[KEEP]
    Phi = (AL[:, :, None] * BE[:, None, :]).reshape(-1, 9) % PR
    tot = pen
    for c in range(3):
        R = np.concatenate([Phi[~clean[c]], Phi[clean[c]]]).copy()
        nwr = int((~clean[c]).sum()); used = np.zeros(len(R), bool); used[nwr:] = True
        for j in range(9):
            cand = np.nonzero((R[:, j] != 0) & ~used)[0]
            if len(cand) == 0: continue
            r = cand[0]; used[r] = True
            inv = pow(int(R[r, j]), PR - 2, PR)
            R[r] = (R[r] * inv) % PR
            f = R[:, j].copy(); f[r] = 0
            nz = np.nonzero(f)[0]
            if len(nz):
                R[nz] = (R[nz] - (f[nz, None] * R[r][None, :]) % PR) % PR
        tot += int((~R[nwr:].any(axis=1)).sum())
    return tot

def rnd():
    return rng.choice([0] * 12 + [1, -1] * 8 + [2, -2] * 4 + [3, -3])

def fresh():
    return np.array([rng.choice([-1, 0, 0, 1]) for _ in range(78)], dtype=np.int64)

t0 = time.time(); best = None; bestp = None; restart = 0
while time.time() - t0 < a.secs:
    restart += 1
    cur = fresh(); cs = score(cur); T = a.T0
    for it in range(a.iters):
        if time.time() - t0 > a.secs: break
        k = rng.randrange(78); old = cur[k]; cur[k] = rnd()
        if cur[k] == old: continue
        ns = score(cur)
        if ns <= cs or rng.random() < np.exp((cs - ns) / T):
            cs = ns
            if best is None or cs < best:
                best = cs; bestp = cur.copy()
                print(f'best {best} restart {restart} it {it} t {time.time()-t0:.0f}', flush=True)
                if best == 0: break
        else:
            cur[k] = old
        T = max(a.TMIN, T * 0.9995)
    if best == 0: break

def side_json(s):
    return {'N': s[0:9].reshape(3, 3).tolist(), 'u': s[9:12].tolist(), 'v': s[12:15].tolist(),
            'a': [s[15 + 7 * c:18 + 7 * c].tolist() for c in range(3)],
            'b': [s[18 + 7 * c:21 + 7 * c].tolist() for c in range(3)], 'h': [int(s[21 + 7 * c]) for c in range(3)]}
res = {'pA': a.pA, 'pB': a.pB, 'sA': sA, 'sB': sB, 'maxl': a.maxl, 'score': best,
       'A': side_json(bestp[0:36]), 'B': side_json(bestp[36:72]), 'x': bestp[72:75].tolist(), 'y': bestp[75:78].tolist()}
print(('FOUND' if best == 0 else 'NOTFOUND') + f' best={best} restarts={restart} secs={time.time()-t0:.0f}')
print('JSON ' + json.dumps(res))
if a.out: json.dump(res, open(a.out, 'w'))

# PAIR-FREE group ROW-LP for ff86 (A fixed; B, C = two symmetric hit slots, total mass 2 over hits with
# {0,1} ⊆ S, 2 ∈ cols S, W ⊆ cols S; tail = fractional <= K boxes of pool(W, H0); cover of F = zeros \ A;
# z_i >= hull lines of F(W_i), W_i = row excess incl. A, slots, tail). min sum z > 14  ==> every (B,C) pair whose
# W ⊇ --W (and H ⊇ --H) is excluded (ROW = rowK1, tools/lib/lean/rowproj_ag25).
# usage: rowgroup.py --W 2,4,8,19,23,28 [--H 0,1] [--caps] [--hitfilt PY] [--tag T] [--budget s]
import sys, time, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from common import *
from rowf import hull
ap = argparse.ArgumentParser(); ap.add_argument('--W', required=True); ap.add_argument('--H', default='0,1')
ap.add_argument('--caps', action='store_true'); ap.add_argument('--K', type=float, default=11)
ap.add_argument('--hitfilt', default='True'); ap.add_argument('--budget', type=float, default=250); ap.add_argument('--tag', default='g')
ap.add_argument('--nowcheck', action='store_true')
def solve(a, verbose=True):
    t0 = time.time()
    W = [int(x) for x in a.W.split(',')] if a.W else []; H = [int(x) for x in a.H.split(',')]
    _, lines = hull(); lines = [(float(a_), float(s_)) for a_, s_, w0, w1 in lines]; NL = len(lines)
    pool = pool_mask(W, H); pidx = np.where(pool)[0]
    Wm = np.zeros(30, bool); Wm[W] = True
    hits = np.where(Rb[:, H].all(1) & Cb[:, 2] & Cb[:, Wm].all(1) & (nr >= 2))[0]
    hits = np.array([k for k in hits if eval(a.hitfilt, {'S': set(np.where(Rb[k])[0].tolist()), 'cols': set(np.where(Cb[k])[0].tolist()), 'k': int(k)})], int)
    A0 = np.zeros(25); A0[Arows] = Am.sum(1)[Arows]
    Acnt = Am.astype(int)
    capc = np.argwhere(Z & ~Am) if a.caps else np.zeros((0, 2), int)  # F cells cap 3; A cells cap 2 for others
    capA = np.argwhere(Am) if a.caps else np.zeros((0, 2), int)
    (print if verbose else (lambda *x, **k: None))('W', W, 'H', H, 'pool', len(pidx), 'hits', len(hits), 'NL', NL, 'caps', a.caps, flush=True)
    r_cov = 0; r_cnt = nF; r_tan = nF + 1; r_cap = r_tan + 25 * NL; r_capA = r_cap + len(capc); nrows = r_capA + len(capA)
    cidF = -np.ones((25, 30), int); cidA = -np.ones((25, 30), int)
    for k, (i, j) in enumerate(capc): cidF[i, j] = k
    for k, (i, j) in enumerate(capA): cidA[i, j] = k
    slopes = np.array([s for _, s in lines])
    def colent(k, count=True):
        rs = np.where(Rb[k])[0]; cs = np.where(Cb[k])[0]; R = []; V = []
        m = np.zeros((25, 30), bool); m[np.ix_(rs, cs)] = True
        f = fid[m & F]; R += list(r_cov + f); V += [-1.0] * len(f)
        if count: R.append(r_cnt); V.append(1.0)
        for i in rs:
            R += list(r_tan + i * NL + np.arange(NL)); V += list(-slopes * len(cs))
        if a.caps:
            q = cidF[m]; q = q[q >= 0]; R += list(r_cap + q); V += [1.0] * len(q)
            q = cidA[m]; q = q[q >= 0]; R += list(r_capA + q); V += [1.0] * len(q)
        return R, V
    b = np.zeros(nrows); b[:nF] = -1; b[r_cnt] = a.K
    for i in range(25):
        for kk, (a_, s_) in enumerate(lines): b[r_tan + i * NL + kk] = -a_ + s_ * (A0[i] - 24)
    b[r_cap:r_capA] = 3; b[r_capA:] = 2
    hitent = [colent(k, count=False) for k in hits]
    Rf64 = Rb.astype(np.float64); Cf64 = Cb.astype(np.float64)
    def loadsW(Wt):
        return (Rf64 * (Cf64 @ Wt.T)).sum(1)
    act = list(pidx[np.argsort(-loads(F.astype(float))[pidx])[:3000]])
    cache = {}; it = 0; best = -1e9
    while True:
        it += 1
        RR = []; CC = []; VV = []
        for q, k in enumerate(act):
            if k not in cache: cache[k] = colent(k)
            R, V = cache[k]; RR += R; CC += [q] * len(R); VV += V
        na = len(act); nh = len(hits)
        for q in range(nh):
            R, V = hitent[q]; RR += R; CC += [na + q] * len(R); VV += V
        for i in range(25):
            RR += list(r_tan + i * NL + np.arange(NL)); CC += [na + nh + i] * NL; VV += [-1.0] * NL
        RR += list(range(nF)); CC += [na + nh + 25] * nF; VV += [-1.0] * nF          # artificial cover
        RR.append(r_cnt); CC.append(na + nh + 26); VV.append(-1.0)                      # artificial count slack
        Aub = sp.csc_matrix((VV, (RR, CC)), shape=(nrows, na + nh + 27))
        Aeq = sp.csr_matrix((np.ones(nh), (np.zeros(nh, int), na + np.arange(nh))), shape=(1, na + nh + 27))
        c = np.zeros(na + nh + 27); c[na + nh:na + nh + 25] = 1; c[na + nh + 25:] = 50.0
        res = linprog(c, A_ub=Aub, b_ub=b, A_eq=Aeq, b_eq=[2.0], bounds=[(0, None)] * (na + nh + 27), method='highs')
        if res.status != 0: (print if verbose else (lambda *x, **k: None))('status', res.status, res.message); break
        g = -res.ineqlin.marginals
        y = np.zeros((25, 30)); y[F] = g[:nF]; mu = g[r_cnt]
        om = (g[r_tan:r_tan + 25 * NL].reshape(25, NL) * slopes[None, :]).sum(1)
        Wt = y + om[:, None] * Z
        if a.caps:
            for kk, (i, j) in enumerate(capc): Wt[i, j] -= g[r_cap + kk]
            for kk, (i, j) in enumerate(capA): Wt[i, j] -= g[r_capA + kk]
        ld = loadsW(Wt); viol = ld[pidx] - mu; vmax = float(viol.max())
        safe = res.fun - a.K * max(vmax, 0); best = max(best, safe)
        (print if verbose else (lambda *x, **k: None))('it', it, 'art %.3f/%.3f' % (res.x[-2], res.x[-1]), 'cols', na, 'obj %.5f' % res.fun, 'mu %.4f' % mu, 'maxviol %.5f' % vmax, 'safe %.5f' % safe, 't %.0fs' % (time.time() - t0), flush=True)
        if vmax < 1e-7 or time.time() - t0 > a.budget: break
        o = np.argsort(-viol)[:1500]; s = set(act)
        act += [int(pidx[q]) for q in o if viol[q] > 1e-7 and int(pidx[q]) not in s]
    nu = res.x[na:na + nh]
    (print if verbose else (lambda *x, **k: None))('slot support:', [(np.where(Rb[hits[q]])[0].tolist(), round(float(nu[q]), 3)) for q in np.where(nu > 1e-6)[0]])
    (print if verbose else (lambda *x, **k: None))('z', np.round(res.x[na + nh:na + nh + 25], 3).tolist())
    np.savez('rowgroup_%s.npz' % a.tag, y=y, om=om, mu=mu, obj=res.fun, act=np.array(act), hits=hits, Wt=Wt)
    (print if verbose else (lambda *x, **k: None))('RESULT', a.tag, 'W', W, 'obj %.5f safe %.5f' % (res.fun, best), 'CLOSED(>14)' if best > 14 else 'OPEN')

    return best, len(hits), res.fun

if __name__ == '__main__':
    solve(ap.parse_args())

#!/usr/bin/env python3
# tool: CONFIGURATION Dantzig-Wolfe relaxation of the c89c3195970c cover model ("stronger columns", TOOL_SPEED_REPORT s.3c):
#       one column = a whole set K of seven distinct 6x9 blocks (ovals) containing A, covering the cells of their UNION
#       (so fractional ovals can no longer double-count overlaps); the 7 other blocks stay ordinary LP columns x_b.
#       master: min 63 sum(lam) + sum |C_b| x_b  s.t. cell c: sum_K lam_K [c in UK] + sum_b x_b [c in b] >= 1,
#               sum lam = 1, sum x = 7 (non-6x9 blocks), lam, x >= 0 (+ optional fixed ovals / excluded ovals for branching).
#       pricing: x by full scan over all non-6x9 blocks; K by weighted max-coverage: multi-start greedy + swap local search
#       (heuristic) and, every --exact-every rounds and at the end, a HiGHS MIP (max sum pi_c u_c, u_c <= sum_{S ni c} y_S,
#       sum y = 7, y_A = 1) whose DUAL BOUND gives a VALID Lagrangian lower bound on the DW LP:
#         LB = y.b + min(0, min rc_x) * 7 + min(0, 63 - sigma - UB_maxcover)
# in: --model c89c_model.npz --out DIR [--fix 'col,col'] [--ban 'col,..'] [--rounds N] [--tl S] [--exact-tl S] [--starts N]   out: DIR/confdw.log (per-round RMP value, #configs, best heuristic rc, Lagrangian LB), DIR/confdw.json (final), DIR/configs.npy
# by: linux 2026-12-21 (bnp_c89c subagent, owner-approved job (d))
import sys, os, json, time, argparse
import numpy as np, scipy.sparse as sp
sys.path.insert(0, '_pylib_highs')
import highspy

INF = highspy.kHighsInf; BIG = 1000.0
ap = argparse.ArgumentParser()
ap.add_argument('--model', default='c89c_model.npz')
ap.add_argument('--out', required=True); ap.add_argument('--fix', default='', help='model cols of ovals every K must contain (besides A)')
ap.add_argument('--ban', default='', help='model cols of ovals no K may contain')
ap.add_argument('--rounds', type=int, default=400); ap.add_argument('--tl', type=float, default=3000)
ap.add_argument('--exact-every', type=int, default=0); ap.add_argument('--exact-tl', type=float, default=120)
ap.add_argument('--starts', type=int, default=24); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--init', default='', help='configs.json from earlier runs / oval_configs.py (list of {"cols": [...]})')
a = ap.parse_args()
os.makedirs(a.out, exist_ok=True); LOG = open(os.path.join(a.out, 'confdw.log'), 'a')


def log(s):
    line = '%s %s' % (time.strftime('%H:%M:%SZ', time.gmtime()), s); print(line, flush=True); LOG.write(line + '\n'); LOG.flush()


log('START %s' % ' '.join(sys.argv))
z = np.load(a.model)
c, is69, nc, kA = z['bsz'], z['is69'], int(z['nc']), int(z['kA']); nb = len(c)
Cov = sp.csc_matrix((np.ones(len(z['indices'])), z['indices'], z['indptr']), shape=(nc, nb))
idx69 = np.flatnonzero(is69 > 0); non = np.flatnonzero(is69 == 0)
O = Cov[:, idx69].T.toarray().astype(bool)           # 1000 x 600 oval cell sets
Of = O.astype(float)
tpos = {int(k): t for t, k in enumerate(idx69)}; tA = tpos[kA]
fixed = [tA] + [tpos[int(k)] for k in a.fix.split(',') if k.strip()]
banned = np.zeros(len(idx69), bool)
for k in a.ban.split(','):
    if k.strip(): banned[tpos[int(k)]] = True
KS = 7
CN = Cov[:, non].tocsc(); CNT = CN.T.tocsr(); cn = c[non]
rng = np.random.default_rng(a.seed)

# ---------------- master
m = nc + 2                                           # cells, convexity (=1), count (=7)
H = highspy.Highs(); H.setOptionValue('output_flag', False); H.setOptionValue('threads', 1); H.setOptionValue('solver', 'simplex')
lp = highspy.HighsLp(); lp.num_row_ = m; lp.num_col_ = 0
lp.row_lower_ = np.r_[np.ones(nc), 1.0, 7.0]; lp.row_upper_ = np.r_[np.full(nc, INF), 1.0, 7.0]
lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lp.a_matrix_.start_ = np.zeros(1, np.int32)
H.passModel(lp)
ar = list(range(m)) + [nc, nc + 1]; av = [1.0] * m + [-1.0, -1.0]; na = len(ar)
H.addCols(na, np.full(na, BIG), np.zeros(na), np.full(na, INF), na, np.arange(na, dtype=np.int32), np.array(ar, np.int32), np.array(av))
inm = np.zeros(len(non), bool); confs = []; confset = set(); ncol_x = []


def add_x(cols):
    cols = np.unique(cols); cols = cols[~inm[cols]]
    if not len(cols): return 0
    sub = CN[:, cols]
    st = sub.indptr[:-1].astype(np.int32)
    # append count-row entry: rebuild as explicit lists
    ip = [0]; ii = []; vv = []
    for t in range(len(cols)):
        r = sub.indices[sub.indptr[t]:sub.indptr[t + 1]]
        ii.append(r); ii.append([nc + 1]); vv.append(np.ones(len(r) + 1)); ip.append(ip[-1] + len(r) + 1)
    H.addCols(len(cols), cn[cols], np.zeros(len(cols)), np.full(len(cols), 7.0), ip[-1], np.array(ip[:-1], np.int32),
              np.concatenate(ii).astype(np.int32), np.concatenate(vv))
    inm[cols] = True; ncol_x.extend(cols.tolist()); return len(cols)


def add_conf(K):
    key = tuple(sorted(int(t) for t in K))
    if key in confset or len(set(key)) != KS: return 0
    cov = np.flatnonzero(O[list(key)].any(0))
    H.addCols(1, np.array([63.0]), np.zeros(1), np.full(1, INF), len(cov) + 1, np.zeros(1, np.int32),
              np.r_[cov, nc].astype(np.int32), np.ones(len(cov) + 1))
    confset.add(key); confs.append(key); return 1


def W(K, pi):
    return float(pi[O[list(K)].any(0)].sum())


def local_search(pi, K):
    """swap local search for max sum_{c in union K} pi_c, fixed ovals kept"""
    K = list(K); free = [p for p in range(KS) if K[p] not in fixed]
    cnt = O[K].sum(0)
    while True:
        best = (1e-9, None, None)
        for p in free:
            cwo = cnt - O[K[p]]
            g = Of @ (pi * (cwo == 0))
            g[banned] = -1; g[K] = -1
            t = int(np.argmax(g)); cur = float(pi[(cwo == 0) & O[K[p]]].sum())
            if g[t] - cur > best[0]: best = (g[t] - cur, p, t)
        if best[1] is None: return K, float(pi[cnt > 0].sum())
        p, t = best[1], best[2]; cnt = cnt - O[K[p]] + O[t]; K[p] = t


def greedy(pi, noise):
    K = list(fixed); cnt = O[K].sum(0)
    while len(K) < KS:
        g = Of @ (pi * (cnt == 0)); g[banned] = -1; g[K] = -1
        if noise: g = g + rng.random(len(g)) * noise * max(1e-9, g.max())
        t = int(np.argmax(g)); K.append(t); cnt = cnt + O[t]
    return K


def price_conf(pi, nstart):
    out = {}
    for s in range(nstart):
        K = greedy(pi, 0.0 if s == 0 else 0.3)
        if s >= nstart // 2:                      # random restarts
            K = list(fixed) + list(rng.choice([t for t in range(len(O)) if t not in fixed and not banned[t]], KS - len(fixed), replace=False))
        K, w = local_search(pi, K)
        out[tuple(sorted(K))] = w
    return sorted(out.items(), key=lambda t: -t[1])


def exact_maxcover(pi, tl):
    """HiGHS MIP: max sum pi_c u_c; returns (best value, dual bound, K)"""
    no = len(O); act = np.flatnonzero(pi > 1e-12)
    Hx = highspy.Highs(); Hx.setOptionValue('output_flag', False); Hx.setOptionValue('threads', 1); Hx.setOptionValue('time_limit', tl)
    Hx.setOptionValue('mip_rel_gap', 1e-6)
    lpx = highspy.HighsLp(); nv = no + len(act); lpx.num_col_ = nv
    lpx.col_cost_ = np.r_[np.zeros(no), -pi[act]]
    lo = np.zeros(nv); hi = np.r_[np.where(banned, 0.0, 1.0), np.ones(len(act))]
    lo[fixed] = 1.0
    lpx.col_lower_ = lo; lpx.col_upper_ = hi
    rows = []; rr = []; vv = []
    for q, cidx in enumerate(act):          # u_c - sum_{S ni c} y_S <= 0
        ss = np.flatnonzero(O[:, cidx]); rows += [q] * (len(ss) + 1); rr += list(ss) + [no + q]; vv += [-1.0] * len(ss) + [1.0]
    q = len(act); rows += [q] * no; rr += list(range(no)); vv += [1.0] * no
    Mx = sp.csc_matrix((vv, (rows, rr)), shape=(len(act) + 1, nv))
    lpx.num_row_ = len(act) + 1; lpx.row_lower_ = np.r_[np.full(len(act), -INF), KS]; lpx.row_upper_ = np.r_[np.zeros(len(act)), KS]
    lpx.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lpx.a_matrix_.start_ = Mx.indptr.astype(np.int32)
    lpx.a_matrix_.index_ = Mx.indices.astype(np.int32); lpx.a_matrix_.value_ = Mx.data
    lpx.integrality_ = [highspy.HighsVarType.kInteger] * no + [highspy.HighsVarType.kContinuous] * len(act)
    Hx.passModel(lpx); Hx.run(); info = Hx.getInfo()
    K = None
    if info.primal_solution_status == 2:
        yv = np.array(Hx.getSolution().col_value[:no]); K = list(np.flatnonzero(yv > 0.5))
    return -info.objective_function_value, -info.mip_dual_bound, K, Hx.modelStatusToString(Hx.getModelStatus())


# ---------------- init columns
add_x(rng.choice(len(non), 3000, replace=False))
if a.init:
    for o in json.load(open(a.init)):
        K = [tpos[int(k)] for k in o['cols']]
        if all(f in K for f in fixed) and not banned[K].any(): add_conf(K)
pi0 = np.ones(nc)
for K, w in price_conf(pi0, 8): add_conf(K)
t0 = time.time(); hist = []; best_lb = -INF; strat = 1
for rd in range(1, a.rounds + 1):
    H.setOptionValue('simplex_strategy', strat); H.run(); strat = 4
    st = H.modelStatusToString(H.getModelStatus())
    if st != 'Optimal':
        H.clearSolver(); H.setOptionValue('simplex_strategy', 0); H.run(); st = H.modelStatusToString(H.getModelStatus())
    sol = H.getSolution(); y = np.array(sol.row_dual); xv = np.array(sol.col_value)
    zrmp = H.getInfo().objective_function_value; art = float(xv[:na].sum())
    pi = np.maximum(y[:nc], 0.0); sig = y[nc]; mu = y[nc + 1]
    rcx = cn - CNT @ pi - mu; rcx[inm] = np.maximum(rcx[inm], 0.0)
    negx = np.flatnonzero(rcx < -1e-9)
    cand = price_conf(pi, a.starts)
    best_rcK = 63.0 - sig - cand[0][1]
    nK = 0
    for K, w in cand:
        if 63.0 - sig - w < -1e-9: nK += add_conf(K)
    exact = None
    if a.exact_every and (rd % a.exact_every == 0):
        bv, ub, Kx, est = exact_maxcover(pi, a.exact_tl)
        if Kx is not None and 63.0 - sig - bv < -1e-9: nK += add_conf(Kx)
        lb = float(pi.sum() + sig + 7 * mu) + 7 * min(0.0, float(rcx.min())) + min(0.0, 63.0 - sig - ub)
        best_lb = max(best_lb, lb); exact = dict(best=bv, ub=ub, status=est, lb=lb)
    nx = add_x(negx[np.argsort(rcx[negx])[:1500]]) if len(negx) else 0
    rec = dict(round=rd, rmp=zrmp, art=art, nconf=len(confs), nx=int(inm.sum()), added_conf=nK, added_x=nx,
               best_rcK=round(best_rcK, 6), min_rcx=round(float(rcx.min()), 6), wall=round(time.time() - t0, 1), exact=exact)
    hist.append(rec); log('ROUND %s' % json.dumps(rec))
    if nK == 0 and nx == 0:
        log('heuristic pricing converged: restricted master %.6f (art %.3g) = an UPPER estimate of the DW LP' % (zrmp, art)); break
    if time.time() - t0 > a.tl: log('time cap'); break
# final exact pricing check for a valid lower bound
sol = H.getSolution(); y = np.array(sol.row_dual); pi = np.maximum(y[:nc], 0.0); sig = y[nc]; mu = y[nc + 1]
rcx = cn - CNT @ pi - mu
bv, ub, Kx, est = exact_maxcover(pi, a.exact_tl)
lb = float(pi.sum() + sig + 7 * mu) + 7 * min(0.0, float(rcx.min())) + min(0.0, 63.0 - sig - ub)
log('FINAL rmp %.6f art %.4g nconf %d | exact max-cover best %.6f dual-bound %.6f (%s) -> valid Lagrangian LB %.6f' %
    (H.getInfo().objective_function_value, float(np.array(sol.col_value)[:na].sum()), len(confs), bv, ub, est, lb))
json.dump(dict(hist=hist, final=dict(rmp=H.getInfo().objective_function_value, lb=lb, exact_best=bv, exact_ub=ub, status=est,
                                      nconf=len(confs))), open(os.path.join(a.out, 'confdw.json'), 'w'), indent=1)
np.save(os.path.join(a.out, 'configs.npy'), np.array([[int(idx69[t]) for t in K] for K in confs], np.int64))
log('DONE')

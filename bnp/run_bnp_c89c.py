#!/usr/bin/env python3
# tool: c89c3195970c driver for bnp_core.py (branch-and-price on the AG25 AREA54 cover model: 339,180 maximal blocks |C| <= 9,
#       600 zero cells covered, 14 blocks, seven 6x9, block A forced, min sum |C|; claim needs LP > 114 everywhere).
#       modes: root (LP + rounds of column-local / row-local Chvatal-Gomory cuts, saved to cuts.npz), tree (best-first B&P,
#       checkpointed, resumable), knuth (random dives = tree-size estimate).
# in: --model c89c_model.npz (lib/f1_build.py, hash ce0201b3ee9f20c7) --out DIR --mode root|tree|knuth
#      [--cuts DIR/cuts.npz] [--rule pair|var|group] [--max-nodes N] [--max-time S] [--dives N --max-depth D --seed S]
#      [--cut-rounds R] [--families col,row,colsub]   out: DIR/run.log, root.json, cuts.npz, nodes.jsonl, hist.jsonl, state.json, pool.npy, dives.jsonl
# by: linux 2026-12-21 (bnp_c89c subagent)
import sys, os, json, time, argparse, math
import numpy as np, scipy.sparse as sp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bnp_core as bc

ap = argparse.ArgumentParser()
ap.add_argument('--model', default='c89c_model.npz')
ap.add_argument('--out', required=True); ap.add_argument('--mode', choices=['root', 'tree', 'knuth'], required=True)
ap.add_argument('--cuts', default=''); ap.add_argument('--rule', default='pair', choices=['pair', 'var', 'group'])
ap.add_argument('--max-nodes', type=int, default=1000); ap.add_argument('--max-time', type=float, default=3600)
ap.add_argument('--dives', type=int, default=5); ap.add_argument('--max-depth', type=int, default=60); ap.add_argument('--seed', type=int, default=1)
ap.add_argument('--cut-rounds', type=int, default=10); ap.add_argument('--families', default='col,row,colsub')
ap.add_argument('--cuts-per-round', type=int, default=200); ap.add_argument('--target', type=float, default=115)
ap.add_argument('--extra-lo', default='', help='JSON {col: lo} extra lower bounds at the root (e.g. an F-1 child)')
a = ap.parse_args()
os.makedirs(a.out, exist_ok=True)
LOG = open(os.path.join(a.out, 'run.log'), 'a')


def log(s):
    line = '%s %s' % (time.strftime('%H:%M:%SZ', time.gmtime()), s); print(line, flush=True); LOG.write(line + '\n'); LOG.flush()


log('START %s' % ' '.join(sys.argv))
z = np.load(a.model)
c, is69, nc, kA = z['bsz'], z['is69'], int(z['nc']), int(z['kA']); nb = len(c)
Pm, Lm = z['P'].astype(np.int64), z['L'].astype(np.int64)
Cov = sp.csc_matrix((np.ones(len(z['indices'])), z['indices'], z['indptr']), shape=(nc, nb))
A = sp.vstack([Cov, sp.csr_matrix(np.vstack([np.ones(nb), is69]))]).tocsc()
INF = bc.INF
rlo = np.r_[np.ones(nc), 14.0, 7.0]; rhi = np.r_[np.full(nc, INF), 14.0, 7.0]
lo0 = np.zeros(nb); lo0[kA] = 1; hi0 = np.full(nb, 7.0)
if a.extra_lo:
    for k, v in json.loads(a.extra_lo).items(): lo0[int(k)] = max(lo0[int(k)], float(v))
Rb = ((Pm[None, :] >> np.arange(25)[:, None]) & 1).astype(bool)      # 25 x nb  point in block
Cb = ((Lm[None, :] >> np.arange(30)[:, None]) & 1).astype(bool)      # 30 x nb  line in block
groups = {'e%d' % j: np.flatnonzero(Cb[j]) for j in range(30)}
groups.update({'d%d' % i: np.flatnonzero(Rb[i]) for i in range(25)})
groups.update({'s%d' % j: np.flatnonzero(Cb[j] & (is69 > 0)) for j in range(30)})      # ovals avoiding line j
groups.update({'o%d' % i: np.flatnonzero(Rb[i] & (is69 > 0)) for i in range(25)})      # ovals through point i
P = bc.Problem(c, A, rlo, rhi, lo0, hi0, kappa=14.0, target=a.target, int_obj=True, groups=groups, prefer=is69 > 0)
P.cover_rows = nc
# cell index -> (i, j)
cell_ij = []
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'lib')); import ag25
for i in range(25):
    for j in range(30):
        if ag25.ZROW[i] >> j & 1: cell_ij.append((i, j))
cell_of = {ij: k for k, ij in enumerate(cell_ij)}
ZCOL = [ag25.ZCOL[j] for j in range(30)]; ZROW = [ag25.ZROW[i] for i in range(25)]

POP8 = np.array([bin(v).count('1') for v in range(256)], np.int64)


def popcnt(x):
    x = x.astype(np.int64); s = np.zeros(x.shape, np.int64)
    for sh in range(0, 40, 8): s += POP8[(x >> sh) & 255]
    return s


def cg_row(kind, idx, mask, k):
    """CG cut from the cells of line idx (kind 'col', points in mask) or of point idx (kind 'row', lines in mask), weight 1/k:
    sum_b ceil(|R_b & mask| / k) x_b over blocks through line idx >= ceil(|mask| / k)  (resp. lines)"""
    if kind == 'col':
        through = Cb[idx]; cnt = popcnt(Pm & mask)
    else:
        through = Rb[idx]; cnt = popcnt(Lm & mask)
    coef = np.where(through, np.ceil(cnt / k), 0.0)
    nzi = np.flatnonzero(coef)
    return dict(idx=nzi, val=coef[nzi], lo=float(math.ceil(bin(mask).count('1') / k)), hi=INF,
                tag='%s %d mask %d k %d' % (kind, idx, mask, k))


def separate(xd, fams, maxcuts):
    """enumerate candidate CG cuts on the LP support; return the most violated ones (violation > 1e-4)"""
    ks = np.array(list(xd.keys()), np.int64); xs = np.array([xd[k] for k in ks])
    Ps, Ls = Pm[ks], Lm[ks]
    cand = []
    seen = set()
    for j in range(30):
        thr = (Ls >> j & 1).astype(bool)
        if not thr.any(): continue
        Pj, xj = Ps[thr], xs[thr]
        masks = set()
        if 'col' in fams: masks.add(ZCOL[j])
        if 'colsub' in fams:
            for p in Pj: masks.add(ZCOL[j] & ~int(p))                    # cells of line j left by one support block
            for s in np.flatnonzero(is69[ks] > 0):
                if Ls[s] >> j & 1: masks.add(ZCOL[j] & ~int(Ps[s]))
        for mk in masks:
            sz = bin(mk).count('1')
            if sz == 0: continue
            cnt = popcnt(Pj & mk)
            for k in range(1, sz + 1):
                rhs = math.ceil(sz / k)
                lhs = float(np.ceil(cnt / k) @ xj)
                if lhs < rhs - 1e-4 and ('col', j, mk, k) not in seen:
                    seen.add(('col', j, mk, k)); cand.append((rhs - lhs, 'col', j, mk, k))
    if 'row' in fams:
        for i in range(25):
            thr = (Ps >> i & 1).astype(bool)
            if not thr.any(): continue
            Li, xi = Ls[thr], xs[thr]
            for mk in [ZROW[i]] + ([ZROW[i] & ~int(l) for l in Li] if 'colsub' in fams else []):
                sz = bin(mk).count('1')
                if sz == 0: continue
                cnt = popcnt(Li & mk)
                for k in range(1, sz + 1):
                    rhs = math.ceil(sz / k); lhs = float(np.ceil(cnt / k) @ xi)
                    if lhs < rhs - 1e-4 and ('row', i, mk, k) not in seen:
                        seen.add(('row', i, mk, k)); cand.append((rhs - lhs, 'row', i, mk, k))
    cand.sort(key=lambda t: -t[0])
    # at most a few cuts per line/point
    out = []; per = {}
    for v, kind, idx, mk, k in cand:
        if per.get((kind, idx), 0) >= 3: continue
        per[(kind, idx)] = per.get((kind, idx), 0) + 1
        out.append((v, kind, idx, mk, k))
        if len(out) >= maxcuts: break
    return out, len(cand)


def save_cuts(cuts, path):
    np.savez(path, ip=np.cumsum([0] + [len(r['idx']) for r in cuts]), idx=np.concatenate([r['idx'] for r in cuts]),
             val=np.concatenate([r['val'] for r in cuts]), lo=np.array([r['lo'] for r in cuts]),
             hi=np.array([r['hi'] for r in cuts]), tag=np.array([r['tag'] for r in cuts]))


def load_cuts(path):
    q = np.load(path); ip = q['ip']; II = q['idx'].astype(np.int64); VV = q['val']; LO = q['lo']; HI = q['hi']; TG = q['tag']
    return [dict(idx=II[ip[t]:ip[t + 1]], val=VV[ip[t]:ip[t + 1]], lo=float(LO[t]), hi=float(HI[t]), tag=str(TG[t]))
            for t in range(len(LO))]


def summary(xd):
    xx = np.zeros(nb)
    for k, v in xd.items(): xx[k] = v
    e = Cb.astype(float) @ xx; d = Rb.astype(float) @ xx
    shp = {}
    for k, v in xd.items():
        key = '%dx%d' % (bin(int(Pm[k])).count('1'), bin(int(Lm[k])).count('1')); shp[key] = shp.get(key, 0) + v
    return dict(nsupp=len(xd), n69_supp=int(sum(1 for k in xd if is69[k])), e=[round(v, 3) for v in e], d=[round(v, 3) for v in d],
                shapes={k: round(v, 3) for k, v in sorted(shp.items(), key=lambda t: -t[1])})


rng = np.random.default_rng(1)
seed = np.r_[np.flatnonzero(is69), rng.choice(nb, 3000, replace=False), [kA], np.flatnonzero(lo0 > 0)]
B = bc.BnP(P, log=log, seed_cols=seed)
log('model blocks %d cells %d nnz %d kA %d' % (nb, nc, Cov.nnz, kA))

if a.mode == 'root':
    t0 = time.time(); B.set_node([])
    r = B.solve(tl=1200)
    xd = B.xmodel(r['x']); s = summary(xd)
    hist = [dict(round=0, lp=r['lp'], ncuts=0, wall=round(time.time() - t0, 1))]
    log('ROOT lp %.6f art %.2e rounds %d wall %.1f pool %d' % (r['lp'], r['art'], r['rounds'], r['wall'], (B.mpos >= 0).sum()))
    log('ROOT x summary %s' % json.dumps(s))
    fams = set(a.families.split(','))
    allcuts = []
    for rd in range(1, a.cut_rounds + 1):
        found, ncand = separate(xd, fams, a.cuts_per_round)
        if not found: log('CUTS round %d: no violated cut (candidates %d)' % (rd, ncand)); break
        rows = [cg_row(kind, idx, mk, k) for v, kind, idx, mk, k in found]
        B.add_cuts(rows); allcuts.extend(rows)
        r = B.solve(tl=1200); xd = B.xmodel(r['x'])
        hist.append(dict(round=rd, lp=r['lp'], ncuts=len(allcuts), added=len(rows), maxviol=round(found[0][0], 4),
                         kinds={kd: sum(1 for f in found if f[1] == kd) for kd in ('col', 'row')}, wall=round(time.time() - t0, 1)))
        log('CUTS round %d: added %d (violated candidates %d, max viol %.4f; top %s) -> LP %.6f rounds %d wall %.1f' %
            (rd, len(rows), ncand, found[0][0], [f[1:] for f in found[:3]], r['lp'], r['rounds'], r['wall']))
    s = summary(xd); log('FINAL x summary %s' % json.dumps(s))
    if allcuts: save_cuts(allcuts, os.path.join(a.out, 'cuts.npz'))
    json.dump(dict(hist=hist, final=s, cuts=[r_['tag'] for r_ in allcuts]), open(os.path.join(a.out, 'root.json'), 'w'), indent=1)
    log('DONE root')
elif a.mode == 'tree':
    if a.cuts: B.add_cuts(load_cuts(a.cuts)); log('loaded %d cuts' % len(B.cuts))
    T = bc.Tree(B, a.out, a.rule, log=log)
    if os.path.exists(os.path.join(a.out, 'state.json')):
        T.load(); log('RESUME nodes done %d open %d global lb %.4f' % (T.done, len(T.open), T.global_lb()))
    else:
        T.push(-INF, 0, [])
    T.run(a.max_nodes, a.max_time)
    log('DONE tree nodes %d open %d closed %d global_lb %.6f incumbent %s t %.0f' %
        (T.done, len(T.open), T.closed, T.global_lb(), None if T.incumbent is None else T.incumbent['val'], T.t_used))
elif a.mode == 'knuth':
    if a.cuts: B.add_cuts(load_cuts(a.cuts)); log('loaded %d cuts' % len(B.cuts))
    bc.knuth_dives(B, a.rule, a.dives, a.max_depth, os.path.join(a.out, 'dives.jsonl'), seed=a.seed, log=log, max_time=a.max_time)
    log('DONE knuth')

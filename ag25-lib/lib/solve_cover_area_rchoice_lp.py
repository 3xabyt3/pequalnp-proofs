#!/usr/bin/env python3
# tool: AG25 cover LP with hull-AREA side rows where the class-0 region is a CHOICE: columns x_b (closed boxes, cost 1, colgen over 360,905) + y_r (one per class-0 case r, cost 0, Σ y = 1, y_r covers H r = E ∩ r × cols(r) and adds |X0 \ S|·|Y0| to area row S); pin rows (Σ_{b∋cell, |C_b|>=c} x >= 1); optional census over forced boxes (--options i,j,mincols: one LP per closed box through cell (i,j) with >= mincols cols, x_B >= 1)
# in: --fixed 'R;R' --cases-file f --area='S:need;..' [--pin i,j,c]... [--options i,j,c] [--K 11] [--shard s/n] [--out res.json]   out: 'root obj v' or 'opt <P,L> obj v' lines + DONE summary
# by: w2 2026-12-21 (f8c4feae4749: class 0 = H r over 2250 r, class 1 >= 11 cols through (11,7))
import sys, json, time, struct, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
ZROW = [F30 & ~m for m in M]


def cols_of(rows):
    L = F30
    for i in rows: L &= ZROW[i]
    return L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed', default=''); ap.add_argument('--cases-file', required=True)
    ap.add_argument('--area', default=''); ap.add_argument('--pin', action='append', default=[]); ap.add_argument('--options', default='')
    ap.add_argument('--K', type=float, default=11); ap.add_argument('--shard', default='0/1'); ap.add_argument('--out', default='')
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--blocks', default=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'data', 'blocks.bin'))
    a = ap.parse_args(); t0 = time.time()
    raw = open(a.blocks, 'rb').read(); n = struct.unpack_from('<I', raw)[0]
    v = np.array(struct.unpack_from('<%dI' % (2 * n), raw, 4), np.int64)
    rm, cm = v[0::2], v[1::2]
    RB = ((rm[:, None] >> np.arange(25)) & 1).astype(bool); CB = ((cm[:, None] >> np.arange(30)) & 1).astype(bool)
    nr, nc = RB.sum(1), CB.sum(1)
    fixed = []
    for s in a.fixed.split(';'):
        if s.strip():
            R = [int(x) for x in s.split(',')]; fixed.append((set(R), cols_of(R)))
    inE = lambda i, j: (ZROW[i] >> j & 1) and not any(i in R and L >> j & 1 for R, L in fixed)
    E = [(i, j) for i in range(25) for j in range(30) if inE(i, j)]
    eid = {c: k for k, c in enumerate(E)}; nE = len(E)
    rr, cc = [], []
    for k, (i, j) in enumerate(E):
        idx = np.nonzero(RB[:, i] & CB[:, j])[0]; rr.append(np.full(len(idx), k)); cc.append(idx)
    Cell = sp.csc_matrix((np.ones(sum(len(x) for x in rr)), (np.concatenate(rr), np.concatenate(cc))), shape=(nE, n))
    arows = []
    for s in a.area.split(';'):
        if not s.strip(): continue
        S, need = s.split(':'); S = [] if S.strip() == '-' else [int(x) for x in S.split(',')]
        w = (nr - RB[:, S].sum(1)) * nc if S else nr * nc
        arows.append((S, float(need), w.astype(float)))
    pins = []
    for p in a.pin:
        i, j, mc = [int(x) for x in p.split(',')]; pins.append(((RB[:, i] & CB[:, j] & (nc >= mc)).astype(float)))
    cases = [[int(x) for x in c.split(',')] for c in open(a.cases_file).read().replace('\n', ';').split(';') if c.strip()]
    # y columns
    Yc_r, Yc_c, Yarea = [], [], []
    for q, r in enumerate(cases):
        Cr = cols_of(r); H = [(i, j) for i in r for j in range(30) if Cr >> j & 1 and inE(i, j)]
        X0 = sorted({i for i, j in H}); Y0 = len({j for i, j in H})
        for c in H: Yc_r.append(eid[c]); Yc_c.append(q)
        Yarea.append([len([i for i in X0 if i not in S]) * Y0 for S, nd, w in arows])
    nY = len(cases)
    Ycell = sp.csc_matrix((np.ones(len(Yc_r)), (Yc_r, Yc_c)), shape=(nE, nY)); Yarea = np.array(Yarea, float).reshape(nY, len(arows))
    print('E', nE, 'boxes', n, 'cases', nY, 'build %.0fs' % (time.time() - t0), flush=True)
    nA, nP = len(arows), len(pins)

    def solve(pool, forced):
        P = np.array(sorted(pool))
        it = 0
        while True:
            it += 1
            Xc = Cell[:, P]
            top = sp.hstack([Xc, Ycell])
            rows = [top]; rhs = [np.ones(nE)]
            for k, (S, nd, w) in enumerate(arows):
                rows.append(sp.csr_matrix(np.concatenate([w[P], Yarea[:, k]])[None])); rhs.append([nd])
            for pv in pins:
                rows.append(sp.csr_matrix(np.concatenate([pv[P], np.zeros(nY)])[None])); rhs.append([1.0])
            A = sp.vstack(rows).tocsr(); b = np.concatenate([np.asarray(x, float) for x in rhs])
            Aeq = sp.csr_matrix(np.concatenate([np.zeros(len(P)), np.ones(nY)])[None])
            lb = np.zeros(len(P) + nY)
            if forced is not None: lb[np.searchsorted(P, forced)] = 1.0
            lp = linprog(np.concatenate([np.ones(len(P)), np.zeros(nY)]), A_ub=-A, b_ub=-b, A_eq=Aeq, b_eq=[1.0],
                         bounds=list(zip(lb, [None] * len(lb))), method='highs')
            if lp.status != 0: return 99.0, P, it
            y = -lp.ineqlin.marginals; u = y[:nE]; k = nE
            rc = 1.0 - Cell.T @ u
            for S, nd, w in arows: rc -= y[k] * w; k += 1
            for pv in pins: rc -= y[k] * pv; k += 1
            neg = np.nonzero(rc < -1e-9)[0]
            if len(neg) == 0 or it > 80: return float(lp.fun), P, it
            P = np.union1d(P, neg[np.argsort(rc[neg])[:3000]])

    seed = set(np.argsort(-np.asarray(Cell.sum(0)).ravel())[:3000].tolist())
    for pv in pins: seed |= set(np.nonzero(pv)[0].tolist())
    val, P, it = solve(seed, None)
    print('root obj %.5f it %d pool %d %.0fs' % (val, it, len(P), time.time() - t0), flush=True)
    res = {'root': val}
    if a.options:
        i, j, mc = [int(x) for x in a.options.split(',')]
        opts = np.nonzero(RB[:, i] & CB[:, j] & (nc >= mc))[0]
        si, sn = [int(x) for x in a.shard.split('/')]
        mine = [o for t, o in enumerate(opts) if t % sn == si]
        if a.limit: mine = mine[:a.limit]
        pool = set(P.tolist())
        for o in mine:
            pool.add(int(o))
            val, P2, it = solve(pool, int(o)); pool = set(P2.tolist())
            key = '%d,%d' % (rm[o], cm[o]); res[key] = val
            print('opt', key, 'rows', int(nr[o]), 'cols', int(nc[o]), 'obj %.5f' % val, '> K' if val > a.K + 1e-6 else '<= K', 'it', it, '%.0fs' % (time.time() - t0), flush=True)
            if a.out: json.dump(res, open(a.out, 'w'))
        vals = [x for k2, x in res.items() if k2 != 'root']
        if vals: print('DONE', len(vals), 'min %.5f' % min(vals), 'low', sum(x <= a.K + 1e-6 for x in vals))
    if a.out: json.dump(res, open(a.out, 'w'))


if __name__ == '__main__':
    main()

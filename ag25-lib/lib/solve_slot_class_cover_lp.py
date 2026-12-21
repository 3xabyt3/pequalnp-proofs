#!/usr/bin/env python3
# tool: AG25 slot-class cover LP with multiplicity cap: fixed boxes + slot classes (each: exact count, required/forbidden rows, required/forbidden cols, max rows) + a free class (forbidden rows/cols); every zero cell covered >= 1 and <= CAP times (fixed boxes included); min free count by column generation over the closed boxes with >= 2 rows; value > FREE excludes
# in: SPEC.json {"fixed":[[rows],[rows,cols]...], "classes":[{"count":2,"rows_in":[0],"rows_out":[23],"cols_in":[],"cols_out":[2],"max_rows":4}], "free":{"rows_out":[0,23],"cols_out":[]}, "cap":3, "free_max":7, "min_rows":2} [--lp-method highs-ipm|highs|highs-ds]   out: 'MIN FREE <v> art <a> (need <= free_max) <secs>'
# by: w6 2026-12-21 (83f1c1cc2b4a, 14-box cover with multiplicity <= 3, tails avoiding the common rows; colgen solve from lib/lp/solve_colgen_lp.py)
import sys, json, time, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25 as g


def solve(c, Aub, bub, Aeq, beq, init=4000, BIG=1000.0, tol=1e-9, maxit=300, log=None, method='highs-ipm'):
    Aub = sp.csc_matrix(Aub); Aeq = sp.csc_matrix(Aeq); nv = Aub.shape[1]; mu, me = Aub.shape[0], Aeq.shape[0]
    rng = np.random.default_rng(1)
    act = np.zeros(nv, bool); act[rng.choice(nv, min(init, nv), replace=False)] = True
    Sub = -sp.identity(mu, format='csc')
    for it in range(maxit):
        idx = np.flatnonzero(act)
        A1 = sp.hstack([Aub[:, idx], Sub, sp.csc_matrix((mu, 2 * me))], format='csc')
        E1 = sp.hstack([Aeq[:, idx], sp.csc_matrix((me, mu)), sp.identity(me, format='csc'), -sp.identity(me, format='csc')], format='csc')
        cc = np.concatenate([c[idx], np.full(mu + 2 * me, BIG)])
        r = linprog(cc, A_ub=A1, b_ub=bub, A_eq=E1, b_eq=beq, bounds=(0, None), method=method)
        red = c - (Aub.T @ r.ineqlin.marginals) - (Aeq.T @ r.eqlin.marginals)
        red[act] = 0
        neg = np.flatnonzero(red < -tol)
        art = r.x[len(idx):].sum()
        if log: log(f'it {it} cols {len(idx)} obj {r.fun:.6f} art {art:.3g} negrc {len(neg)}')
        if len(neg) == 0: return r.fun, art
        act[neg[np.argsort(red[neg])[:max(2000, len(idx) // 4)]]] = True
    return None, None


def rm(L): return sum(1 << int(i) for i in L)


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('spec')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method: highs-ipm (default since 2026-12-21, IPX + crossover = basic x and exact duals), highs (old default), highs-ds')
    a = ap.parse_args()
    sp_ = json.load(open(a.spec)); cap = sp_.get('cap', 3); pc = g.pc
    fixed = [g.box(rm(f[0])) if len(f) == 1 else (rm(f[0]), rm(f[1])) for f in sp_['fixed']]
    allb = [b for b in g.blocks() if pc(b[0]) >= sp_.get('min_rows', 2)]

    def filt(cl):
        ri, ro, ci, co = rm(cl.get('rows_in', [])), rm(cl.get('rows_out', [])), rm(cl.get('cols_in', [])), rm(cl.get('cols_out', []))
        mr = cl.get('max_rows', 99)
        return [n for n, b in enumerate(allb) if b[0] & ri == ri and not b[0] & ro and b[1] & ci == ci and not b[1] & co and pc(b[0]) <= mr]
    classes = sp_['classes']; groups = [filt(cl) for cl in classes] + [filt(sp_['free'])]
    print('class options', [len(x) for x in groups], flush=True)
    Z = sorted(g.ZEROS); zi = {c: t for t, c in enumerate(Z)}
    mult = np.zeros(len(Z))
    for f in fixed:
        for c in g.cells(f): mult[zi[c]] += 1
    if mult.max() > cap: print('MIN FREE inf (fixed boxes exceed cap)'); return
    off = np.cumsum([0] + [len(x) for x in groups]); nv = off[-1]; ng = len(groups)
    R = []; C = []; cvec = np.zeros(nv); cvec[off[-2]:] = 1.0
    for gi, gr in enumerate(groups):
        for t, n in enumerate(gr):
            for c in g.cells(allb[n]): R.append(zi[c]); C.append(off[gi] + t)
    Mx = sp.csr_matrix((np.ones(len(R)), (R, C)), shape=(len(Z), nv))
    need = np.flatnonzero(mult == 0)
    Aub = sp.vstack([-Mx[need, :], Mx]).tocsr()
    bub = np.concatenate([-np.ones(len(need)), cap - mult])
    Aeq = sp.lil_matrix((ng - 1, nv))
    for gi in range(ng - 1): Aeq[gi, off[gi]:off[gi + 1]] = 1
    beq = np.array([cl['count'] for cl in classes], float)
    print('residual cells', len(need), flush=True)
    t = time.time(); obj, art = solve(cvec, Aub, bub, Aeq.tocsr(), beq, log=lambda m: print(m, flush=True), method=a.lp_method)
    print('MIN FREE', obj, 'art', art, '(need <= %s)' % sp_.get('free_max'), round(time.time() - t, 1), flush=True)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
# tool: column-generation LP solver: min c.x s.t. A_ub x <= b_ub, A_eq x = b_eq, x >= 0 over a huge column set (e.g. 360,905 maximal blocks x slot groups), artificial slacks at cost BIG, HiGHS master, add the most negative reduced costs
# in: import: solve(c, Aub, bub, Aeq, beq, init=3000, init_idx=None, BIG=1000.0, tol=1e-9, maxit=200, log=None, method='highs-ipm') -> (obj, art, idx, res);  CLI: model.npz (c, Aub, bub[, Aeq, beq] as scipy sparse/np arrays) [--json out] [--lp-method highs-ipm|highs|highs-ds]   out: 'obj <v> art <a> cols <n>' (+ JSON obj, art, support)
# by: linux-harvest 2026-12-20 (from w2/pd6b7/colgen.py (11 identical copies: w2/p92ea, w5/p31aa, w6/sace4, ...), w2/p85c6/lp.py, w6/sa053/lp.py)
"""Column generation for cover / slot LPs (python3 -I).  Drop-in for the scratch `from colgen import solve`:

    # cp tools/lib/lp/solve_colgen_lp.py work/scratch/wN/<unit>/   (owner rule: run / import your copy)
    import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from solve_colgen_lp import solve
    obj, art, idx, r = solve(c, Aub, bub, Aeq, beq, log=print)
(python3 -I does not put the script's folder on sys.path, hence the explicit insert.)

Rows of A_ub are usually cover rows written as  -Σ x_b <= -1  (and degree rows -Σ deg <= -need).
art = total artificial slack in the final master (art > 0: infeasible / BIG too small).
idx = active column indices; r = the scipy result of the last master (r.x[:len(idx)] = x on idx).
obj is None when maxit is reached.  Same algorithm and defaults as the 11 scratch copies (seeded rng 1).
method / --lp-method: scipy linprog method, default 'highs-ipm' since 2026-12-21 (2.7x root, 1.6x branch vs the old
'highs' on the slotlp gate model, same values; IPX ends with crossover, so the duals used for pricing are exact).

CLI (for a saved model):  solve_colgen_lp.py model.npz  where model.npz has c, Aub (as data/indices/indptr/shape
of a CSR via save_model below), bub, optional Aeq/beq.  save_model(path, c, Aub, bub, Aeq=None, beq=None).
"""
import sys, time, json, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog


def solve(c, Aub, bub, Aeq, beq, init=3000, init_idx=None, BIG=1000.0, tol=1e-9, maxit=200, log=None, method='highs-ipm'):
    Aub = sp.csc_matrix(Aub); Aeq = sp.csc_matrix(Aeq); nv = Aub.shape[1]; mu, me = Aub.shape[0], Aeq.shape[0]
    rng = np.random.default_rng(1)
    act = np.zeros(nv, bool); act[rng.choice(nv, min(init, nv), replace=False)] = True
    if init_idx is not None:
        act[:] = False; act[init_idx] = True
    Sub = -sp.identity(mu, format='csc')
    for it in range(maxit):
        idx = np.flatnonzero(act)
        A1 = sp.hstack([Aub[:, idx], Sub, sp.csc_matrix((mu, 2 * me))], format='csc')
        E1 = sp.hstack([Aeq[:, idx], sp.csc_matrix((me, mu)), sp.identity(me, format='csc'), -sp.identity(me, format='csc')], format='csc')
        cc = np.concatenate([c[idx], np.full(mu + 2 * me, BIG)])
        if me:
            r = linprog(cc, A_ub=A1, b_ub=bub, A_eq=E1, b_eq=beq, bounds=(0, None), method=method)
        else:
            r = linprog(cc, A_ub=A1, b_ub=bub, bounds=(0, None), method=method)
        lam = r.ineqlin.marginals
        red = c - (Aub.T @ lam)
        if me:
            red = red - (Aeq.T @ r.eqlin.marginals)
        red[act] = 0
        neg = np.flatnonzero(red < -tol)
        art = r.x[len(idx):].sum()
        if log:
            log(f'it {it} cols {len(idx)} obj {r.fun:.6f} art {art:.3g} negrc {len(neg)} minrc {red.min():.4g}')
        if len(neg) == 0:
            return r.fun, art, idx, r
        k = neg[np.argsort(red[neg])[:max(2000, len(idx) // 4)]]
        act[k] = True
    return None, None, idx, r


def save_model(path, c, Aub, bub, Aeq=None, beq=None):
    Aub = sp.csr_matrix(Aub)
    d = dict(c=np.asarray(c, float), bub=np.asarray(bub, float), ub_data=Aub.data, ub_indices=Aub.indices,
             ub_indptr=Aub.indptr, ub_shape=np.array(Aub.shape))
    if Aeq is not None and Aeq.shape[0]:
        Aeq = sp.csr_matrix(Aeq)
        d.update(beq=np.asarray(beq, float), eq_data=Aeq.data, eq_indices=Aeq.indices, eq_indptr=Aeq.indptr,
                 eq_shape=np.array(Aeq.shape))
    np.savez(path, **d)


def load_model(path):
    z = np.load(path)
    Aub = sp.csr_matrix((z['ub_data'], z['ub_indices'], z['ub_indptr']), shape=tuple(z['ub_shape']))
    n = Aub.shape[1]
    if 'eq_data' in z:
        Aeq = sp.csr_matrix((z['eq_data'], z['eq_indices'], z['eq_indptr']), shape=tuple(z['eq_shape'])); beq = z['beq']
    else:
        Aeq = sp.csr_matrix((0, n)); beq = np.zeros(0)
    return z['c'], Aub, z['bub'], Aeq, beq


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('model', help='.npz written by save_model()')
    ap.add_argument('--init', type=int, default=3000); ap.add_argument('--BIG', type=float, default=1000.0)
    ap.add_argument('--maxit', type=int, default=200); ap.add_argument('--quiet', action='store_true')
    ap.add_argument('--json', help='write {obj, art, support: [[col, x], ...]}')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method: highs-ipm (default since 2026-12-21, IPX + crossover = basic x and exact duals), highs (old default), highs-ds')
    a = ap.parse_args()
    c, Aub, bub, Aeq, beq = load_model(a.model)
    t = time.time()
    obj, art, idx, r = solve(c, Aub, bub, Aeq, beq, init=a.init, BIG=a.BIG, maxit=a.maxit,
                             log=None if a.quiet else (lambda m: print(m, flush=True)), method=a.lp_method)
    print('obj', obj, 'art', art, 'cols', len(idx), '%.1fs' % (time.time() - t), flush=True)
    if a.json:
        x = r.x[:len(idx)]
        json.dump({'obj': obj, 'art': art, 'support': [[int(i), float(v)] for i, v in zip(idx, x) if v > 1e-12]},
                  open(a.json, 'w'))
    sys.exit(0 if obj is not None else 2)


if __name__ == '__main__':
    main()

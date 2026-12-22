#!/usr/bin/env python3
# tool: exact CP-SAT feasibility of 'K closed zero boxes of the AG25 table (rows x common zero columns, Galois-closed) with per-box area >= AMIN, total area window, >= NBIG boxes of area >= ABIG, leave at most min(GMAX, GFAC * min box area) cells of the target uncovered'; target = zeros minus fixed boxes (row sets, closure columns). INFEASIBLE = exact proof for that case
# in: (needs ortools: pip install ortools, or ORTOOLS_PATH=<dir>) --fixed 'R;R;..' (rows, comma) --K 9 --amin 34 --sum-lo 437 --sum-hi 460 --sum-ne 450 --nbig 5 --abig 48 --gfac 2 --gmax 110 --time S --workers W [--hint-json F] [--out F]   out: one line 'RESULT <INFEASIBLE|FEASIBLE|UNKNOWN> ...' (+ boxes when FEASIBLE), JSON to --out
# by: w5 2026-12-22 (dc1619b1d6d7: '9 closed K + H, |G| <= 2 min ar' vacuity reading of mask 557122 pieces)
"""python3 -I; OR-tools from tools/_pylib_ortools.
Model: slots k < K, x[k,i] row bits, y[k,j] col bits with closure both ways (y[k,j] <-> no chosen row has a 1 in column j;
x[k,i] <-> row i is zero on every chosen column), cell[k,c] = x & y on zero cells, area_k = sum cell; area_k >= amin;
slots k < nbig: area_k >= abig (WLOG: any nbig big boxes go first); sum_lo <= sum area <= sum_hi, sum != sum_ne;
cov_c = OR_k cell[k,c] on target cells, uncovered = |T| - sum cov <= gfac * area_k for every k and <= gmax;
symmetry: area_k >= area_{k+1} inside the big group and inside the rest (the statement's K is sorted by area).
Soundness: any K satisfying the hypotheses gives a model (boxes of the statement are closed, nonempty: area >= amin > 0)."""
import sys, os, argparse, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
for p in [os.environ.get('ORTOOLS_PATH', ''), os.path.join(HERE, '..', '..', '_pylib_ortools')]:
    if os.path.isdir(p):
        sys.path.insert(0, p)
        break
from ortools.sat.python import cp_model

M0 = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
      138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
      272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
NR, NC = 25, 30


def z(i, j):
    return not (M0[i] >> j) & 1


def closure_cols(R):
    return [j for j in range(NC) if all(z(i, j) for i in R)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed', required=True, help="row sets of fixed boxes 'r,r;r,r' (columns = common zero columns)")
    ap.add_argument('--K', type=int, default=9)
    ap.add_argument('--amin', type=int, default=34)
    ap.add_argument('--sum-lo', type=int, default=0)
    ap.add_argument('--sum-hi', type=int, default=10 ** 6)
    ap.add_argument('--sum-ne', type=int, default=-1)
    ap.add_argument('--nbig', type=int, default=0)
    ap.add_argument('--abig', type=int, default=48)
    ap.add_argument('--gfac', type=int, default=2)
    ap.add_argument('--gmax', type=int, default=10 ** 6)
    ap.add_argument('--time', type=float, default=300)
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--out')
    ap.add_argument('--fix', default='', help="sanity: fix slot k's rows 'r,r;r,r' (slot order)")
    a = ap.parse_args()
    fixed = [[int(t) for t in s.split(',')] for s in a.fixed.split(';') if s]
    zeros = [(i, j) for i in range(NR) for j in range(NC) if z(i, j)]
    skip = set()
    for R in fixed:
        for j in closure_cols(R):
            for i in R:
                skip.add((i, j))
    T = [c for c in zeros if c not in skip]
    m = cp_model.CpModel()
    K = a.K
    x = {(k, i): m.NewBoolVar('x%d_%d' % (k, i)) for k in range(K) for i in range(NR)}
    y = {(k, j): m.NewBoolVar('y%d_%d' % (k, j)) for k in range(K) for j in range(NC)}
    area = []
    cells = {}
    for k in range(K):
        for j in range(NC):
            ones = [i for i in range(NR) if not z(i, j)]
            # y <-> no chosen row with a 1 in column j
            for i in ones:
                m.AddImplication(y[k, j], x[k, i].Not())
            m.AddBoolOr([y[k, j]] + [x[k, i] for i in ones])
        for i in range(NR):
            ones = [j for j in range(NC) if not z(i, j)]
            for j in ones:
                m.AddImplication(x[k, i], y[k, j].Not())
            m.AddBoolOr([x[k, i]] + [y[k, j] for j in ones])
        cs = []
        for (i, j) in zeros:
            v = m.NewBoolVar('c%d_%d_%d' % (k, i, j))
            m.AddImplication(v, x[k, i]); m.AddImplication(v, y[k, j])
            m.AddBoolOr([v, x[k, i].Not(), y[k, j].Not()])
            cells[k, i, j] = v; cs.append(v)
        ak = m.NewIntVar(0, 54, 'a%d' % k)
        m.Add(ak == sum(cs))
        m.Add(ak >= a.amin)
        if k < a.nbig:
            m.Add(ak >= a.abig)
        area.append(ak)
    for k, Rs in enumerate([t for t in a.fix.split(';') if t]):
        R = {int(v) for v in Rs.split(',')}
        for i in range(NR):
            m.Add(x[k, i] == (1 if i in R else 0))
    for k in range(K - 1):
        if (k < a.nbig) == (k + 1 < a.nbig):
            m.Add(area[k] >= area[k + 1])
    tot = sum(area)
    m.Add(tot >= a.sum_lo); m.Add(tot <= a.sum_hi)
    if a.sum_ne >= 0:
        m.Add(tot != a.sum_ne)
    cov = []
    for (i, j) in T:
        v = m.NewBoolVar('u%d_%d' % (i, j))
        ks = [cells[k, i, j] for k in range(K)]
        m.AddBoolOr([v.Not()] + ks)
        for c in ks:
            m.AddImplication(c, v)
        cov.append(v)
    unc = len(T) - sum(cov)
    m.Add(unc <= a.gmax)
    for k in range(K):
        m.Add(unc <= a.gfac * area[k])
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = a.time
    s.parameters.num_search_workers = a.workers
    t0 = time.time()
    st = s.Solve(m)
    name = s.StatusName(st)
    res = {'fixed': fixed, 'target': len(T), 'status': name, 'wall': round(time.time() - t0, 1),
           'bound': s.BestObjectiveBound() if False else None, 'conflicts': s.NumConflicts()}
    line = 'RESULT %s target %d wall %.1f conflicts %d' % (name, len(T), res['wall'], s.NumConflicts())
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        boxes = [[i for i in range(NR) if s.Value(x[k, i])] for k in range(K)]
        ar = [s.Value(area[k]) for k in range(K)]
        res['boxes'] = boxes; res['areas'] = ar
        res['uncovered'] = len(T) - sum(s.Value(v) for v in cov)
        line += ' areas %s uncovered %d boxes %s' % (ar, res['uncovered'], boxes)
    print(line, flush=True)
    if a.out:
        json.dump(res, open(a.out, 'w'))


if __name__ == '__main__':
    main()

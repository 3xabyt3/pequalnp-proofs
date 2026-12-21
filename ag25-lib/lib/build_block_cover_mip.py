#!/usr/bin/env python3
# tool: MILP over the 360,905 maximal zero blocks of the AG25 25x30 pattern: choose a multiset of blocks covering the target cells (min count / min total columns / feasibility) or maximising the union of K blocks, with exact-count, shape-count, row-degree, area-window and forced-block side rows; HiGHS 1.16.1 (highspy) with scipy milp fallback
# in: [--target-excl ROWS[:COLS]]... [--max-cols N] [--shape RxC] [--count K] [--shape-count RxC=n] [--shape-min RxC=n] [--min-row-deg q] [--area LO HI] [--force ROWS] [--mult m] [--obj cols|count|area|none|maxunion] [--time s] [--build-only] [--engine highs|scipy]   out: 'blocks .. cells .. nnz .. model hash ..', status/obj/dual bound, SOLUTION [(rowmask, colmask, mult)]
# by: linux-harvest-C 2026-12-20 (from w5/uc89c/big.py, w5/uc89c/u7.py, w6/s2ea7/milp.py)
"""build_block_cover_mip.py  (python3 -I; numpy + scipy + optional highspy; self-contained)

Block = maximal all-zero rectangle (P rows, L columns) of the AG(2,5) 25x30 pattern, sorted by (-area, (P, L)).
Variables x_b (integer, 0..--mult).  Rows:
  cover   every target cell (zeros minus --target-excl boxes) >= 1             (all objectives except maxunion)
  count   sum x = K (--count K) ; --count-max K gives <= K
  shape   sum over blocks with |P|=R,|L|=C of x  = n (--shape-count RxC=n) or >= n (--shape-min RxC=n)
  degree  each row i lies in >= q - credit_i chosen blocks (--min-row-deg q; --credit ROWS gives credit 1 to those rows, repeatable)
  area    LO <= sum area_b x_b <= HI (--area LO HI)
  force   x_b >= 1 for the block of --force ROWS (rows closed upward)
Candidate filters: --max-cols N, --shape RxC (only that shape), --min-area N.
--obj cols (sum |L|), count, area, none, or maxunion (maximise covered target cells: extra y_c <= sum x over blocks through c;
 needs --count K; cover rows are dropped).
Reproduces w5/uc89c/big.py:  --max-cols 9 --count 14 --shape-count 6x9=7 --mult 7 --force 0,1,5,6,13,23 --obj cols
 (blocks 24500-ish, same model hash 'blocks N cells 600 nnz .. model hash ..' as big.py) and u7.py: --shape 6x9 --count K --obj maxunion.
HiGHS: tries import highspy from tools/_pylib_highs (path of this file's ../../_pylib_highs or --highs-path), else scipy milp
(old HiGHS 1.2.0).  --build-only prints the model line and exits.
"""
import sys, os, time, hashlib, argparse
import numpy as np
from scipy.sparse import csr_matrix, vstack, hstack, identity

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
pc = lambda m: bin(m).count('1')
bits = lambda x: [i for i in range(x.bit_length()) if x >> i & 1]


def cols_of(P):
    c = F30
    for i in bits(P):
        c &= ZROW[i]
    return c


def rows_of(L):
    r = F25
    for j in bits(L):
        r &= ZCOL[j]
    return r


def all_blocks():
    seen = {F25}; st = [F25]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V); st.append(V)
    bl = []
    for U in seen:
        L = cols_of(U)
        if L and rows_of(L) == U:
            bl.append((U, L))
    bl.sort(key=lambda b: (-pc(b[0]) * pc(b[1]), b))
    return bl


def parse_box(s):
    r, _, c = s.partition(':')
    rows = [int(t) for t in r.split(',')]
    cols = [int(t) for t in c.split(',')] if c else bits(cols_of(sum(1 << i for i in rows)))
    return rows, cols


def shape(s):
    r, c = s.split('x'); return int(r), int(c)


def solve(c, A, rlo, rhi, lo, hi, integ, TL, engine, hpath, gap0=True):
    if engine == 'highs':
        for p in [hpath, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '_pylib_highs'),
                  '_pylib_highs']:
            if p and os.path.isdir(p):
                sys.path.insert(0, p)
        try:
            import highspy
        except Exception as e:
            print('highspy not importable (%s); falling back to scipy milp' % e, flush=True)
            engine = 'scipy'
    if engine == 'highs':
        Am = A.tocsc()
        H = highspy.Highs()
        H.setOptionValue('output_flag', True); H.setOptionValue('log_to_console', False)
        H.setOptionValue('log_file', 'highs.log')
        H.setOptionValue('threads', 1); H.setOptionValue('time_limit', TL)
        if gap0:
            H.setOptionValue('mip_rel_gap', 0.0)
        lp = highspy.HighsLp()
        lp.num_col_ = len(c); lp.num_row_ = A.shape[0]
        lp.col_cost_ = c; lp.col_lower_ = lo; lp.col_upper_ = hi
        lp.row_lower_ = np.where(np.isinf(rlo), -highspy.kHighsInf, rlo)
        lp.row_upper_ = np.where(np.isinf(rhi), highspy.kHighsInf, rhi)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_ = Am.indptr.astype(np.int32); lp.a_matrix_.index_ = Am.indices.astype(np.int32)
        lp.a_matrix_.value_ = Am.data
        lp.integrality_ = [highspy.HighsVarType.kInteger] * len(c)
        H.passModel(lp)
        t0 = time.time(); H.run()
        info = H.getInfo()
        print('engine highspy status', H.modelStatusToString(H.getModelStatus()), 'time', round(time.time() - t0), flush=True)
        print('obj', info.objective_function_value, 'dual bound', info.mip_dual_bound, 'gap', info.mip_gap, 'nodes', info.mip_node_count)
        x = np.array(H.getSolution().col_value) if info.primal_solution_status == 2 else None
        return x
    from scipy.optimize import milp, LinearConstraint, Bounds
    t0 = time.time()
    r = milp(c, constraints=LinearConstraint(A.tocsr(), rlo, rhi), integrality=np.ones(len(c)), bounds=Bounds(lo, hi),
             options={'time_limit': TL, 'disp': False, 'mip_rel_gap': 0})
    print('engine scipy status', r.status, r.message, 'time', round(time.time() - t0), flush=True)
    print('obj', r.fun, 'dual bound', getattr(r, 'mip_dual_bound', None), 'gap', getattr(r, 'mip_gap', None))
    return r.x


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--target-excl', action='append', default=[])
    ap.add_argument('--max-cols', type=int, default=30)
    ap.add_argument('--min-area', type=int, default=0)
    ap.add_argument('--shape')
    ap.add_argument('--count', type=int)
    ap.add_argument('--count-max', type=int)
    ap.add_argument('--shape-count', action='append', default=[])
    ap.add_argument('--shape-min', action='append', default=[])
    ap.add_argument('--min-row-deg', type=int)
    ap.add_argument('--credit', action='append', default=[])
    ap.add_argument('--area', type=int, nargs=2)
    ap.add_argument('--force', action='append', default=[])
    ap.add_argument('--mult', type=int, default=1)
    ap.add_argument('--obj', default='cols', choices=['cols', 'count', 'area', 'none', 'maxunion'])
    ap.add_argument('--time', type=float, default=300)
    ap.add_argument('--engine', default='highs', choices=['highs', 'scipy'])
    ap.add_argument('--highs-path')
    ap.add_argument('--build-only', action='store_true')
    a = ap.parse_args()

    bl = [b for b in all_blocks() if pc(b[1]) <= a.max_cols and pc(b[0]) * pc(b[1]) >= a.min_area]
    if a.shape:
        r, c = shape(a.shape); bl = [b for b in bl if pc(b[0]) == r and pc(b[1]) == c]
    nb = len(bl)
    skip = set()
    for s in a.target_excl:
        rs, cs = parse_box(s); skip |= {(i, j) for i in rs for j in cs}
    cell = {}
    for i in range(25):
        for j in range(30):
            if ZROW[i] >> j & 1 and (i, j) not in skip:
                cell[i * 30 + j] = len(cell)
    nc = len(cell)
    rws, cls = [], []
    for k, (P, L) in enumerate(bl):
        for i in bits(P):
            for j in bits(L):
                t = cell.get(i * 30 + j)
                if t is not None:
                    rws.append(t); cls.append(k)
    Cov = csr_matrix((np.ones(len(rws)), (rws, cls)), shape=(nc, nb))
    area = np.array([float(pc(P) * pc(L)) for P, L in bl])
    bsz = np.array([float(pc(L)) for P, L in bl])
    rowsA, rlo, rhi, names = [], [], [], []
    ones = np.ones(nb)
    if a.count is not None:
        rowsA.append(csr_matrix(ones[None, :])); rlo.append(a.count); rhi.append(a.count)
    if a.count_max is not None:
        rowsA.append(csr_matrix(ones[None, :])); rlo.append(0); rhi.append(a.count_max)
    shp = lambda s: np.array([1.0 if (pc(P), pc(L)) == shape(s) else 0.0 for P, L in bl])
    shape_rows = []
    for t in a.shape_count:
        s, n = t.split('='); shape_rows.append(shp(s)); rowsA.append(csr_matrix(shape_rows[-1][None, :])); rlo.append(int(n)); rhi.append(int(n))
    for t in a.shape_min:
        s, n = t.split('='); rowsA.append(csr_matrix(shp(s)[None, :])); rlo.append(int(n)); rhi.append(np.inf)
    if a.min_row_deg:
        credit = [sum(1 for cr in a.credit if i in [int(t) for t in cr.split(',')]) for i in range(25)]
        RM = csr_matrix(([1.0] * sum(pc(P) for P, L in bl),
                         ([i for P, L in bl for i in bits(P)], [k for k, (P, L) in enumerate(bl) for i in bits(P)])), shape=(25, nb))
        rowsA.append(RM); rlo.extend(max(0, a.min_row_deg - credit[i]) for i in range(25)); rhi.extend([np.inf] * 25)
    if a.area:
        rowsA.append(csr_matrix(area[None, :])); rlo.append(a.area[0]); rhi.append(a.area[1])
    lo = np.zeros(nb); hi = np.full(nb, float(a.mult))
    for f in a.force:
        P = sum(1 << int(t) for t in f.split(','))
        b = (rows_of(cols_of(P)), cols_of(P)); lo[bl.index(b)] = 1
    side = vstack(rowsA).tocsr() if rowsA else csr_matrix((0, nb))
    sr_lo = np.array(rlo, float); sr_hi = np.array(rhi, float)
    h = hashlib.sha256(np.r_[bsz, shape_rows[0] if shape_rows else np.zeros(0), Cov.indices, Cov.indptr].tobytes()).hexdigest()[:16]
    print('blocks', nb, 'cells', nc, 'nnz', Cov.nnz, 'model hash', h, 'side rows', side.shape[0], flush=True)
    if a.build_only:
        return
    if a.obj == 'maxunion':
        # y_c - sum_{b through c} x_b <= 0 ; sum x = K
        A = vstack([hstack([-Cov, identity(nc)]), hstack([side, csr_matrix((side.shape[0], nc))])]).tocsr()
        rl = np.r_[np.full(nc, -np.inf), sr_lo]; rh = np.r_[np.zeros(nc), sr_hi]
        c = np.r_[np.zeros(nb), -np.ones(nc)]
        x = solve(c, A, rl, rh, np.r_[lo, np.zeros(nc)], np.r_[hi, np.ones(nc)], None, a.time, a.engine, a.highs_path, gap0=False)
        if x is not None:
            print('union', int(round(sum(x[nb:]))))
    else:
        A = vstack([Cov, side]).tocsr()
        rl = np.r_[np.ones(nc), sr_lo]; rh = np.r_[np.full(nc, np.inf), sr_hi]
        c = {'cols': bsz, 'count': ones, 'area': area, 'none': np.zeros(nb)}[a.obj]
        x = solve(c, A, rl, rh, lo, hi, None, a.time, a.engine, a.highs_path)
    if x is not None:
        sel = [(k, int(round(v))) for k, v in enumerate(x[:nb]) if v > 0.5]
        print('SOLUTION', [(bl[k][0], bl[k][1], m) for k, m in sel])


if __name__ == '__main__':
    main()

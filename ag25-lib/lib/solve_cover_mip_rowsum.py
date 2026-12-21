#!/usr/bin/env python3
# tool: exact MILP (HiGHS highspy, 1 thread) for AG25 residual covers: K free closed boxes (integer multiplicity) + fixed boxes cover every zero, row/col degree >= deg, Σ|rows|·x bounds, Σ|cols|·x bound, row-count class rows, and a pin set (>= 1 free box with row i, col j, lo<=|rows|<=hi); feasibility -> SOLUTION list (refutation witness) or INFEASIBLE (proof hint, not a certificate)
# in: --fixed-rows 'R;R' --K 12 [--rowsum-min S] [--rowsum-max S] [--colsum-min S] [--pin i,j,lo,hi] [--count lo,hi,eq|ge|le,n]... [--deg 3] [--time s] [--mult m] [--box ROWS]... [--keep-file keep.txt] [--keep-shapes 'r,c;r,c' (restricts the pool: search only)]   out: status line + SOLUTION [(rows, cols, mult)]
# by: w2 2026-12-21 (6e34344e1f62, cover_exclusion B={6,9,12} tall-box row-sum piece)
import sys, os, time, struct, argparse
import numpy as np, scipy.sparse as sp
HP = '_pylib_highs'
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
bits = lambda x: [i for i in range(x.bit_length()) if x >> i & 1]
pc = lambda x: bin(x).count('1')


def closed_from_rows(rs):
    L = F30
    for i in rs: L &= ZROW[i]
    return sum(1 << i for i in range(25) if ZROW[i] & L == L), L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed-rows', default=''); ap.add_argument('--K', type=int, default=12)
    ap.add_argument('--rowsum-min', type=float); ap.add_argument('--rowsum-max', type=float)
    ap.add_argument('--colsum-min', type=float); ap.add_argument('--pin', default='')
    ap.add_argument('--count', action='append', default=[]); ap.add_argument('--deg', type=int, default=3)
    ap.add_argument('--time', type=float, default=600); ap.add_argument('--mult', type=int, default=12)
    ap.add_argument('--box', action='append', default=[], help='rows of a closed box forced (x_b >= 1); repeatable; kept in the pool')
    ap.add_argument('--keep-file', default='', help='restrict the pool to the blocks listed (rows cols ...) e.g. a reduced-cost-fixing keep list (sound when built for this model)')
    ap.add_argument('--keep-shapes', default=''); ap.add_argument('--log', default='highs_cover.log')
    ap.add_argument('--blocks', default=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'data', 'blocks.bin'))
    a = ap.parse_args()
    sys.path.insert(0, HP); import highspy
    fixed = [closed_from_rows([int(x) for x in s.split(',')]) for s in a.fixed_rows.split(';') if s.strip()]
    raw = open(a.blocks, 'rb').read(); n = struct.unpack_from('<I', raw)[0]
    v = struct.unpack_from('<%dI' % (2 * n), raw, 4); bl = [(v[2 * k], v[2 * k + 1]) for k in range(n)]
    forced = [closed_from_rows([int(x) for x in s_.split(',')]) for s_ in a.box]
    if a.keep_file:
        kk = {(int(l.split()[0]), int(l.split()[1])) for l in open(a.keep_file) if l.strip()} | set(forced)
        bl = [b for b in bl if b in kk]
    if a.keep_shapes:
        ks = {tuple(int(x) for x in s.split(',')) for s in a.keep_shapes.split(';')}
        bl = [b for b in bl if (pc(b[0]), pc(b[1])) in ks]
    N = len(bl)
    zeros = [(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1]
    fcov = set()
    for P, L in fixed: fcov |= {(i, j) for i in bits(P) for j in bits(L)}
    resid = [c for c in zeros if c not in fcov]; rid = {c: t for t, c in enumerate(resid)}
    nr = np.array([pc(P) for P, L in bl], float); nc = np.array([pc(L) for P, L in bl], float)
    ri, ci = [], []
    for k, (P, L) in enumerate(bl):
        for i in bits(P):
            for j in bits(L):
                t = rid.get((i, j))
                if t is not None: ri.append(t); ci.append(k)
    rows = [sp.csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(len(resid), N))]
    lo = [np.ones(len(resid))]; hi = [np.full(len(resid), np.inf)]
    R = sp.csr_matrix(([1.0] * int(nr.sum()), ([i for P, L in bl for i in bits(P)], [k for k, (P, L) in enumerate(bl) for _ in bits(P)])), shape=(25, N))
    C = sp.csr_matrix(([1.0] * int(nc.sum()), ([j for P, L in bl for j in bits(L)], [k for k, (P, L) in enumerate(bl) for _ in bits(L)])), shape=(30, N))
    rows += [R, C]
    lo += [np.array([a.deg - sum(1 for P, L in fixed if P >> r & 1) for r in range(25)], float),
           np.array([a.deg - sum(1 for P, L in fixed if L >> r & 1) for r in range(30)], float)]
    hi += [np.full(25, np.inf), np.full(30, np.inf)]
    def add(vec, l, h): rows.append(sp.csr_matrix(vec.reshape(1, -1))); lo.append(np.array([l])); hi.append(np.array([h]))
    add(np.ones(N), a.K, a.K)
    if a.rowsum_min is not None or a.rowsum_max is not None:
        add(nr, a.rowsum_min if a.rowsum_min is not None else -np.inf, a.rowsum_max if a.rowsum_max is not None else np.inf)
    if a.colsum_min is not None: add(nc, a.colsum_min, np.inf)
    for s in a.count:
        l_, h_, op, m = s.split(','); vv = ((nr >= int(l_)) & (nr <= int(h_))).astype(float); m = float(m)
        add(vv, m if op in ('eq', 'ge') else -np.inf, m if op in ('eq', 'le') else np.inf)
    for fb in forced:
        add(np.array([1.0 if b == fb else 0.0 for b in bl]), 1, np.inf)
    if a.pin:
        i, j, l_, h_ = [int(x) for x in a.pin.split(',')]
        add(np.array([1.0 if P >> i & 1 and L >> j & 1 and l_ <= pc(P) <= h_ else 0.0 for P, L in bl]), 1, np.inf)
    A = sp.vstack(rows, format='csc'); rlo = np.concatenate(lo); rhi = np.concatenate(hi)
    print(f'blocks {N} resid {len(resid)} rows {A.shape[0]} nnz {A.nnz}', flush=True)
    H = highspy.Highs(); H.setOptionValue('output_flag', True); H.setOptionValue('log_to_console', False)
    H.setOptionValue('log_file', a.log); H.setOptionValue('threads', 1); H.setOptionValue('time_limit', a.time)
    lp = highspy.HighsLp(); lp.num_col_ = N; lp.num_row_ = A.shape[0]
    lp.col_cost_ = np.zeros(N); lp.col_lower_ = np.zeros(N); lp.col_upper_ = np.full(N, float(a.mult))
    inf = highspy.kHighsInf
    lp.row_lower_ = np.where(np.isinf(rlo), -inf, rlo); lp.row_upper_ = np.where(np.isinf(rhi), inf, rhi)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lp.a_matrix_.start_ = A.indptr; lp.a_matrix_.index_ = A.indices
    lp.a_matrix_.value_ = A.data; lp.integrality_ = [highspy.HighsVarType.kInteger] * N
    t0 = time.time(); H.passModel(lp); H.run()
    st = H.modelStatusToString(H.getModelStatus()); print('status', st, 'time', round(time.time() - t0), flush=True)
    if 'Optimal' in st or 'Feasible' in st.lower():
        x = np.array(H.getSolution().col_value); sol = [(bits(bl[k][0]), bits(bl[k][1]), int(round(x[k]))) for k in np.flatnonzero(x > 0.5)]
        print('SOLUTION', sol)


if __name__ == '__main__':
    main()

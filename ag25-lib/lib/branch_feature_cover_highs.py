#!/usr/bin/env python3
# tool: branch-and-bound on integer box-feature aggregates (row/col degree, #boxes with >= r rows, #boxes with = r rows, colsum, area) for the AG25 residual cover LP restricted to an rc-fixed keep pool with one forced box, row-profile CG cuts, strong branching; same maths and output as branch_feature_cover_lp.py but sparse + ONE persistent HiGHS model, every branch / strong-branch LP a warm dual simplex (addRow, solve, deleteRows, setBasis); closes when every leaf LP > K
# in: --keep keep.txt (rows cols lines from solve_cover_lp_rowsum.py --rc-out) --box ROWS [--fixed-rows 'R;R'] [--rowsum-min 101] [--K 12] [--depth 5] [--time 520] [--cand 25] [--pre 'coldeg10>=3,coldeg24>=3' resume a node] [--stats: time/iterations on cand lines + final '# stats' line]; past --time it also stops strong branching early (old tool only checked at node entry)   out: LP0/LP1/x profile/cand/branch/LEAF/OPEN lines, 'CLOSED|NOT CLOSED leaves n nodes m time t'
# by: w2 2026-12-21 (subagent; faster sparse warm-start version of branch_feature_cover_lp.py). Sound only if keep.txt was built for the same model (same fixed boxes, forced box, rowsum, K).
import sys, time, argparse, re, numpy as np, scipy.sparse as sp
sys.path.insert(0, '_pylib_highs')
import highspy
ap = argparse.ArgumentParser(); ap.add_argument('--keep', required=True); ap.add_argument('--box', required=True)
ap.add_argument('--fixed-rows', default='0,1,5,6,13,23;6,9,12'); ap.add_argument('--rowsum-min', type=int, default=101)
ap.add_argument('--K', type=float, default=12); ap.add_argument('--depth', type=int, default=5); ap.add_argument('--time', type=float, default=520); ap.add_argument('--cand', type=int, default=25); ap.add_argument('--pre', default='', help="preset branches 'feat<=n,feat>=n' (resume an OPEN node)")
ap.add_argument('--stats', action='store_true', help='append time/simplex iterations to cand lines and print a final # stats line')
args = ap.parse_args(); K = args.K; RS = args.rowsum_min
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
bits = lambda x: [i for i in range(x.bit_length()) if x >> i & 1]
def closed_from_rows(rs):
    L = F30
    for i in rs: L &= ZROW[i]
    return sum(1 << i for i in range(25) if ZROW[i] & L == L), L
T0 = time.time()
fixed = [closed_from_rows([int(v) for v in s.split(',')]) for s in args.fixed_rows.split(';') if s.strip()]
PB = closed_from_rows([int(v) for v in args.box.split(',')])
bl = [tuple(int(v) for v in l.split()[:2]) for l in open(args.keep)]
if PB not in bl: bl.append(PB)
N = len(bl)
fc = {(i, j) for P, L in fixed for i in bits(P) for j in bits(L)}
resid = [(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1 and (i, j) not in fc]
Pa = np.array([P for P, L in bl], np.int64); La = np.array([L for P, L in bl], np.int64)
Rb = ((Pa[None, :] >> np.arange(25)[:, None]) & 1).astype(bool)      # 25 x N
Cb = ((La[None, :] >> np.arange(30)[:, None]) & 1).astype(bool)      # 30 x N
ri = np.array([i for i, j in resid], int); cj = np.array([j for i, j in resid], int)
A = sp.csr_matrix((Rb[ri] & Cb[cj]).astype(float))                   # cover rows
R = Rb.astype(float); C = Cb.astype(float)
nr = R.sum(0)
rn = [3 - sum(P >> i & 1 for P, L in fixed) for i in range(25)]; cn = [3 - sum(L >> j & 1 for P, L in fixed) for j in range(30)]
e = np.zeros(N); e[bl.index(PB)] = 1
cuts = []
for s in range(0, 13):
    for k in range(2, 13):
        cuts.append((np.ceil((nr - s) / k), -(-(RS - 12 * s) // k)))
G = sp.vstack([A, sp.csr_matrix(R), sp.csr_matrix(C), sp.csr_matrix(nr[None]), sp.csr_matrix(e[None]),
               sp.csr_matrix(np.array([c for c, _ in cuts]))]).tocsc()
G.eliminate_zeros(); G.sort_indices()
h = np.concatenate([np.ones(len(resid)), np.asarray(rn, float), np.asarray(cn, float), [RS], [1.0], [float(b) for _, b in cuts]])
ncut = len(cuts); nbase = G.shape[0]; cut_rows = np.arange(nbase - ncut, nbase)
inf = highspy.kHighsInf
H = highspy.Highs(); H.setOptionValue('output_flag', False); H.setOptionValue('threads', 1)
H.setOptionValue('solver', 'simplex'); H.setOptionValue('simplex_strategy', 1)
lp = highspy.HighsLp(); lp.num_col_ = N; lp.num_row_ = nbase
lp.col_cost_ = np.ones(N); lp.col_lower_ = np.zeros(N); lp.col_upper_ = np.full(N, inf)
rlo0 = h.copy(); rlo0[cut_rows] = -inf                               # LP0: no CG cuts
lp.row_lower_ = rlo0; lp.row_upper_ = np.full(nbase, inf)
lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lp.a_matrix_.num_col_ = N; lp.a_matrix_.num_row_ = nbase
lp.a_matrix_.start_ = G.indptr.astype(np.int32); lp.a_matrix_.index_ = G.indices.astype(np.int32); lp.a_matrix_.value_ = G.data.astype(float)
H.passModel(lp)
ST = {'lp': 0, 'it': 0}
OPT = highspy.HighsModelStatus.kOptimal; INF = highspy.HighsModelStatus.kInfeasible
def solve(want_x=False):
    """re-solve the current model (warm from the current basis); (obj, x) or (99.0, None) if infeasible"""
    for attempt in range(2):
        H.run(); ST['lp'] += 1; ST['it'] += H.getInfo().simplex_iteration_count
        st = H.getModelStatus()
        if st == OPT:
            return H.getInfo().objective_function_value, (np.array(H.getSolution().col_value) if want_x else None)
        if st == INF: return 99.0, None
        print('# warning: HiGHS status %s, cold re-solve' % H.modelStatusToString(st), flush=True)
        H.clearSolver()
    raise SystemExit('HiGHS failed: status %s' % H.modelStatusToString(st))
v0, x = solve(True); print('LP0 keep pool', N, 'obj %.5f' % v0, flush=True)
H.setOptionValue('presolve', 'off')
for r in cut_rows: H.changeRowBounds(int(r), float(h[r]), inf)
v1, x = solve(True); print('LP1 + profile CG cuts obj %.5f' % v1, flush=True)
# features
F = {}
for i in range(25): F['rowdeg%d' % i] = R[i]
for j in range(30): F['coldeg%d' % j] = C[j]
for r in range(2, 21): F['n_ge%d' % r] = (nr >= r).astype(float)
for r in sorted(set(nr.astype(int))): F['n_eq%d' % r] = (nr == r).astype(float)
F['colsum'] = C.sum(0); F['area'] = nr * C.sum(0)
FI = {name: np.flatnonzero(f).astype(np.int32) for name, f in F.items()}
print('x profile:', {int(r): round(float(x[nr == r].sum()), 3) for r in sorted(set(nr.astype(int))) if x[nr == r].sum() > 1e-6})
def push(name, op, n):
    idx = FI[name]; val = F[name][idx]
    if op == '<=': H.addRow(-inf, float(n), len(idx), idx, val)
    else: H.addRow(float(n), inf, len(idx), idx, val)
def pop():
    H.deleteRows(1, np.array([H.getNumRow() - 1], np.int32))
ncand = 0; tcand = 0.0; itcand = 0
def best_branch(x, B):
    global ncand, tcand, itcand
    best = None
    cand = sorted(((abs((f @ x) - np.floor(f @ x) - 0.5), name) for name, f in F.items() if abs(f @ x - round(f @ x)) >= 1e-4))[:args.cand]
    for _, name in cand:
        f = F[name]; v = f @ x; t1 = time.time(); i1 = ST['it']
        push(name, '<=', np.floor(v)); lo, _ = solve(); pop(); H.setBasis(B)
        push(name, '>=', np.ceil(v)); hi, _ = solve(); pop(); H.setBasis(B)
        dt = time.time() - t1; ncand += 1; tcand += dt; itcand += ST['it'] - i1
        sc = (min(lo, hi), max(lo, hi))
        print('    cand %s %.3f: %.4f / %.4f' % (name, v, lo, hi) + (' [%.2fs it %d]' % (dt, ST['it'] - i1) if args.stats else ''), flush=True)
        if best is None or sc > best[0]: best = (sc, name, v, lo, hi)
        if min(lo, hi) > K + 1e-6: break
        if time.time() - T0 > args.time: break      # out of time: branch on the best so far, children print OPEN (resume with --pre)
    return best
leaves = 0; nodes = 0
def bb(path, depth):
    global leaves, nodes
    nodes += 1
    v, x = solve(True)
    if v > K + 1e-6: leaves += 1; print('LEAF', path, '%.4f' % v, flush=True); return True
    if depth >= args.depth or time.time() - T0 > args.time: print('OPEN', path, '%.5f' % v, flush=True); return False
    B = H.getBasis()
    b = best_branch(x, B)
    if b is None: print('INTEGRAL-FEATURES OPEN', path, '%.5f' % v, flush=True); return False
    _, name, val, lo, hi = b
    print('  ' * depth + 'branch %s (%.3f): <=%d -> %.4f, >=%d -> %.4f' % (name, val, np.floor(val), lo, np.ceil(val), hi), flush=True)
    push(name, '<=', np.floor(val)); a = bb(path + [name + '<=%d' % np.floor(val)], depth + 1); pop(); H.setBasis(B)
    push(name, '>=', np.ceil(val)); c = bb(path + [name + '>=%d' % np.ceil(val)], depth + 1); pop(); H.setBasis(B)
    return a and c
pre = [m for m in args.pre.split(',') if m.strip()]
for m in pre:
    name, op, n = re.fullmatch(r'(\w+)(<=|>=)(\d+)', m.strip()).groups(); push(name, op, int(n))
ok = bb(pre, 0)
print('CLOSED' if ok else 'NOT CLOSED', 'leaves', leaves, 'nodes', nodes, 'time %.0f' % (time.time() - T0))
if args.stats:
    print('# stats: LPs %d simplex it %d; strong-branch candidates %d, %.2f s and %.0f it per candidate (2 LPs)' % (ST['lp'], ST['it'], ncand, tcand / max(ncand, 1), itcand / max(ncand, 1)), flush=True)

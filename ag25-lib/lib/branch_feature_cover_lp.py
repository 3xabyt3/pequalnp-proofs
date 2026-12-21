#!/usr/bin/env python3
# tool: branch-and-bound on integer box-feature aggregates (row/col degree, #boxes with >= r rows, colsum, area) for the AG25 residual cover LP restricted to an rc-fixed keep pool with one forced box; strong branching picks the feature whose weaker leaf is highest; adds row-profile CG cuts; closes when every leaf LP > K
# in: --keep keep.txt (rows cols lines from solve_cover_lp_rowsum.py --rc-out) --box ROWS [--fixed-rows 'R;R'] [--rowsum-min 101] [--K 12] [--depth 5] [--time 520] [--cand 25 most fractional features per node] [--pre 'coldeg10>=3,coldeg24>=3' resume a node]   out: branch/LEAF/OPEN lines, 'CLOSED|NOT CLOSED leaves n nodes m time t'
# by: w2 2026-12-21 (b485f0187caf; generalised from the 6e34344e1f62 Fable consult fb.py). Sound only if keep.txt was built for the same model (same fixed boxes, forced box, rowsum, K).
import sys, time, argparse, numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
ap = argparse.ArgumentParser(); ap.add_argument('--keep', required=True); ap.add_argument('--box', required=True)
ap.add_argument('--fixed-rows', default='0,1,5,6,13,23;6,9,12'); ap.add_argument('--rowsum-min', type=int, default=101)
ap.add_argument('--K', type=float, default=12); ap.add_argument('--depth', type=int, default=5); ap.add_argument('--time', type=float, default=520); ap.add_argument('--cand', type=int, default=25); ap.add_argument('--pre', default='', help="preset branches 'feat<=n,feat>=n' (resume an OPEN node)")
args = ap.parse_args(); K = args.K; RS = args.rowsum_min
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
T0 = time.time()
fixed = [closed_from_rows([int(v) for v in s.split(',')]) for s in args.fixed_rows.split(';') if s.strip()]
PB = closed_from_rows([int(v) for v in args.box.split(',')])
bl = [tuple(int(v) for v in l.split()[:2]) for l in open(args.keep)]
if PB not in bl: bl.append(PB)
N = len(bl)
fc = {(i,j) for P,L in fixed for i in bits(P) for j in bits(L)}
resid = [(i,j) for i in range(25) for j in range(30) if ZROW[i]>>j&1 and (i,j) not in fc]
A = np.zeros((len(resid), N))
for t,(i,j) in enumerate(resid):
    for k,(P,L) in enumerate(bl):
        if P>>i&1 and L>>j&1: A[t,k]=1
R = np.array([[P>>i&1 for P,L in bl] for i in range(25)], float)
C = np.array([[L>>j&1 for P,L in bl] for j in range(30)], float)
nr = R.sum(0)
rn = [3-sum(P>>i&1 for P,L in fixed) for i in range(25)]; cn = [3-sum(L>>j&1 for P,L in fixed) for j in range(30)]
e = np.zeros(N); e[bl.index(PB)] = 1
G = [A, R, C, nr[None], e[None]]; h = [np.ones(len(resid)), rn, cn, [RS], [1]]
def solve(G, h):
    r = linprog(np.ones(N), A_ub=-sp.vstack([sp.csr_matrix(g) for g in G]).tocsr(), b_ub=-np.concatenate([np.asarray(v, float) for v in h]), bounds=(0, None), method='highs')
    return (r.fun, r.x) if r.status == 0 else (99.0, None)
v0, x = solve(G, h); print('LP0 keep pool', N, 'obj %.5f' % v0, flush=True)
cuts = []
for s in range(0, 13):
    for k in range(2, 13):
        cuts.append((np.ceil((nr - s) / k), -(-(RS - 12 * s) // k)))
Gc = G + [np.array([c for c, _ in cuts])]; hc = h + [[b for _, b in cuts]]
v1, x = solve(Gc, hc); print('LP1 + profile CG cuts obj %.5f' % v1, flush=True)
viol = [(s, k) for (s, k), (c, b) in zip([(s, k) for s in range(13) for k in range(2, 13)], cuts)]
# features
F = {}
for i in range(25): F['rowdeg%d' % i] = R[i]
for j in range(30): F['coldeg%d' % j] = C[j]
for r in range(2, 21): F['n_ge%d' % r] = (nr >= r).astype(float)
for r in sorted(set(nr.astype(int))): F['n_eq%d' % r] = (nr == r).astype(float)
F['colsum'] = C.sum(0); F['area'] = nr * C.sum(0)
print('x profile:', {int(r): round(float(x[nr == r].sum()), 3) for r in sorted(set(nr.astype(int))) if x[nr == r].sum() > 1e-6})
def best_branch(G, h, x):
    best = None
    cand = sorted(((abs((f @ x) - np.floor(f @ x) - 0.5), name) for name, f in F.items() if abs(f @ x - round(f @ x)) >= 1e-4))[:args.cand]
    for _, name in cand:
        f = F[name]; v = f @ x
        lo, _ = solve(G + [-f[None]], h + [[-np.floor(v)]]); hi, _ = solve(G + [f[None]], h + [[np.ceil(v)]])
        sc = (min(lo, hi), max(lo, hi)); print('    cand %s %.3f: %.4f / %.4f' % (name, v, lo, hi), flush=True)
        if best is None or sc > best[0]: best = (sc, name, v, lo, hi)
        if min(lo, hi) > K + 1e-6: break
    return best
leaves = 0; nodes = 0
def bb(G, h, path, depth):
    global leaves, nodes
    nodes += 1
    v, x = solve(G, h)
    if v > K + 1e-6: leaves += 1; print('LEAF', path, '%.4f' % v, flush=True); return True
    if depth >= args.depth or time.time() - T0 > args.time: print('OPEN', path, '%.5f' % v, flush=True); return False
    b = best_branch(G, h, x)
    if b is None: print('INTEGRAL-FEATURES OPEN', path, '%.5f' % v, flush=True); return False
    _, name, val, lo, hi = b; f = F[name]
    print('  ' * depth + 'branch %s (%.3f): <=%d -> %.4f, >=%d -> %.4f' % (name, val, np.floor(val), lo, np.ceil(val), hi), flush=True)
    a = bb(G + [-f[None]], h + [[-np.floor(val)]], path + [name + '<=%d' % np.floor(val)], depth + 1)
    c = bb(G + [f[None]], h + [[np.ceil(val)]], path + [name + '>=%d' % np.ceil(val)], depth + 1)
    return a and c
import re
pre = [m for m in args.pre.split(',') if m.strip()]
for m in pre:
    name, op, n = re.fullmatch(r'(\w+)(<=|>=)(\d+)', m.strip()).groups(); f = F[name]
    if op == '<=': Gc = Gc + [-f[None]]; hc = hc + [[-int(n)]]
    else: Gc = Gc + [f[None]]; hc = hc + [[int(n)]]
ok = bb(Gc, hc, pre, 0)
print('CLOSED' if ok else 'NOT CLOSED', 'leaves', leaves, 'nodes', nodes, 'time %.0f' % (time.time() - T0))

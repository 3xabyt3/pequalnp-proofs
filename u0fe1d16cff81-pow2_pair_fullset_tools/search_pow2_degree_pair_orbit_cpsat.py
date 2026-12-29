# tool: exact CP-SAT search of exponent tables d : subsets of [n] -> N, 0 <= d S <= |S|, CONSTANT ON ORBITS of a permutation group (generators given), with F = 2^d and G = 2^(|S|-d) both of multilinear degree <= a (Moebius rows of every set of size > a), parity d S + d S^c = a mod 2 (tight n = 2a), d(empty) = 0, optional pins; prints a model (re-checked exactly on all 2^n sets) or INFEASIBLE / UNKNOWN
# in: --n 10 --a 5 --gen '4 5 6 7 8 9' --gen '0 1 2 3' (cycles, space-separated points; ';' separates cycles of one generator) [--pin MASK:V ...] [--time 120]   out: RESULT FOUND (+ table, nonproduct flag) | INFEASIBLE | UNKNOWN
# by: 2026-12-29 (0fe1d16cff81, Opus lead: construction route via tables invariant under a transitive group on the full 6-set X smaller than S_6)
import argparse, itertools, sys, os
for _p in [os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '_pylib_ortools')]:
    if os.path.isdir(_p): sys.path.insert(0, _p); break
from ortools.sat.python import cp_model

ap = argparse.ArgumentParser()
ap.add_argument('--n', type=int, required=True); ap.add_argument('--a', type=int, required=True)
ap.add_argument('--gen', action='append', default=[], help="one generator as cycles: '4 5 6 7 8 9;0 1'")
ap.add_argument('--pin', action='append', default=[], help='MASK:V (d of that set fixed)')
ap.add_argument('--time', type=float, default=120); ap.add_argument('--workers', type=int, default=1)
args = ap.parse_args()
n, a = args.n, args.a; N = 1 << n; full = N - 1
pc = [bin(S).count('1') for S in range(N)]

perms = []
for g in args.gen:
    p = list(range(n))
    for cyc in g.split(';'):
        pts = [int(x) for x in cyc.split()]
        for i, x in enumerate(pts): p[x] = pts[(i + 1) % len(pts)]
    perms.append(p)

def app(p, S):
    T = 0
    for i in range(n):
        if S >> i & 1: T |= 1 << p[i]
    return T

orb = [-1] * N; reps = []
for S in range(N):
    if orb[S] >= 0: continue
    k = len(reps); reps.append(S); stack = [S]; orb[S] = k
    while stack:
        X = stack.pop()
        for p in perms:
            Y = app(p, X)
            if orb[Y] < 0: orb[Y] = k; stack.append(Y)
print(f'orbits {len(reps)} of {N} sets, {len(perms)} generators', flush=True)

m = cp_model.CpModel()
x = {}  # x[k, v] one-hot
for k, S in enumerate(reps):
    s = pc[S]
    for v in range(s + 1): x[k, v] = m.NewBoolVar(f'x{k}_{v}')
    m.AddExactlyOne([x[k, v] for v in range(s + 1)])
m.Add(x[orb[0], 0] == 1)
pins = {}
for t in args.pin:
    mk, v = (int(z) for z in t.split(':')); pins[mk] = v
    if v > pc[mk]: print('RESULT INFEASIBLE (pin above |S|)'); sys.exit(0)
    m.Add(x[orb[mk], v] == 1)
# parity d S + d S^c = a mod 2
for k, S in enumerate(reps):
    kc = orb[full ^ S]
    for v in range(pc[S] + 1):
        for w in range(pc[full ^ S] + 1):
            if (v + w - a) % 2: m.AddBoolOr([x[k, v].Not(), x[kc, w].Not()])
# Moebius rows for orbit reps of size > a (rows are orbit-invariant)
for S in reps:
    if pc[S] <= a: continue
    cntF = {}; cntG = {}
    U = S
    while True:
        sg = -1 if pc[U] & 1 else 1; k = orb[U]
        for v in range(pc[U] + 1):
            cntF[(k, v)] = cntF.get((k, v), 0) + sg * (1 << v)
            cntG[(k, v)] = cntG.get((k, v), 0) + sg * (1 << (pc[U] - v))
        if U == 0: break
        U = (U - 1) & S
    m.Add(sum(c * x[kv] for kv, c in cntF.items() if c) == 0)
    m.Add(sum(c * x[kv] for kv, c in cntG.items() if c) == 0)

sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = args.time; sol.parameters.num_workers = args.workers
st = sol.Solve(m)
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    d = [0] * N
    for S in range(N):
        k = orb[S]; d[S] = next(v for v in range(pc[S] + 1) if sol.Value(x[k, v]))
    ok = True
    for S in range(N):
        if pc[S] <= a: continue
        f = g = 0; U = S
        while True:
            sg = -1 if pc[U] & 1 else 1; f += sg * (1 << d[U]); g += sg * (1 << (pc[U] - d[U]))
            if U == 0: break
            U = (U - 1) & S
        if f or g: ok = False; break
    ok = ok and all((d[S] + d[full ^ S] - a) % 2 == 0 for S in range(N)) and all(d[mk] == v for mk, v in pins.items())
    J = sum(1 << i for i in range(n) if d[1 << i]); prod = all(d[S] == pc[S & J] for S in range(N))
    print(f'RESULT FOUND recheck={"OK" if ok else "FAIL"} product={prod}')
    print('TABLE', ' '.join(map(str, d)))
elif st == cp_model.INFEASIBLE: print('RESULT INFEASIBLE')
else: print('RESULT UNKNOWN', sol.StatusName(st))

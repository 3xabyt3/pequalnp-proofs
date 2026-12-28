#!/usr/bin/env python3
# tool: exact F_p CNF (p odd prime) of the R_K(5) Laplace-layer pieces with a 3-TERM PRODUCT DEPENDENCY (b5a76f1a4880, sibling
#       dcedc5948772; parent 6bc040e9608d): 4 terms, row 0 = 1, row 1 = d_j(t) zero-free with d_{a0} = -d_{a1}, rows 2..4 = T t i j
#       zero-free with T t i (i+2) = 1 (no T000/T001 or +-1 hyps unless --t000 / --pm1), all 120 sgn equations, and
#       --vdep c,c,c: some v with v0 = 1, v1, v2 != 0, v3 = 0 kills the 6 product vectors prod_i T t i pi(i) on those columns.
#       Symmetry: terms 0..2 sorted by log T t 0 0 (sound: v rescales after relabelling terms 0..2). A model = counterexample over F_p.
#       --cols c,c: only the sgn equations with sigma(1) in those columns (core); --l1: for each N-row k at most 2 terms have
#       T t k a0 = T t k a1 (lemma L1 of the b5a7 consult, from Lemma M: e^k = d o (N(k,a0) - N(k,a1)) has <= 2 zeros).
# in: p a0 a1 out.cnf [--vdep 1,3,4] [--cols 0,2] [--l1] [--t000] [--pm1] [--decode solver.out]   out: DIMACS CNF (+ decode check)
# by: w2 2026-12-28 (b5a76f1a4880), from encode_permrank_laplace_unit_cnf.py (w5)
import sys, itertools, json
p = int(sys.argv[1]); A0 = int(sys.argv[2]); A1 = int(sys.argv[3]); out = sys.argv[4]
T000 = '--t000' in sys.argv; PM1 = '--pm1' in sys.argv
VDEP = list(map(int, sys.argv[sys.argv.index('--vdep') + 1].split(','))) if '--vdep' in sys.argv else None
KERZF = DIMONE = False
COLS = set(map(int, sys.argv[sys.argv.index('--cols') + 1].split(','))) if '--cols' in sys.argv else None  # calibration: only p with p1 in COLS
assert A0 != A1 and p % 2 == 1
m = p - 1; h = m // 2  # log of -1
g = next(x for x in range(2, p) if len({pow(x, k, p) for k in range(m)}) == m)
LOG = {pow(g, k, p): k for k in range(m)}
nv = 0; cl = []
def new():
    global nv; nv += 1; return nv
def onehot(k, allowed=None):
    v = [new() for _ in range(k)]
    al = range(k) if allowed is None else allowed
    cl.append([v[x] for x in al])
    cl.extend([[-v[a], -v[b]] for a, b in itertools.combinations(range(k), 2)])
    cl.extend([[-v[x]] for x in range(k) if allowed is not None and x not in allowed])
    return v
def binop(x, y, k, f):
    z = onehot(k)
    for u in range(len(x)):
        for w in range(len(y)):
            cl.append([-x[u], -y[w], z[f(u, w)]])
    return z
def log2val(lg):  # value one-hot (index = field element, 0 excluded)
    vv = onehot(p, list(range(1, p)))
    for u in range(m): cl.append([-lg[u], vv[pow(g, u, p)]])
    return vv
T = {}
for t in range(4):
    for i in range(3):
        for j in range(5):
            if j == i + 2 or (T000 and (t, i, j) == (0, 0, 0)): T[t, i, j] = onehot(m, [0])
            else: T[t, i, j] = onehot(m)
D = {}
for j in range(5):
    if j == A0: continue
    for t in range(4): D[j, t] = onehot(m)
for t in range(4):  # d_{a0} = -d_{a1}
    D[A0, t] = onehot(m)
    for u in range(m): cl.append([-D[A1, t][u], D[A0, t][(u + h) % m]])
LEX = [(0, 1), (1, 2)] if (VDEP and not T000) else [] if VDEP else [(1, 2), (2, 3)]
for a, b in LEX:  # lex terms on log T t 0 0
    for u in range(m):
        for w in range(u): cl.append([-T[a, 0, 0][u], -T[b, 0, 0][w]])
for u in (range(5) if PM1 else []):  # some entry off column u is not +-1
    cl.append([T[t, i, j][v] for t in range(4) for i in range(3) for j in range(5) if j != u
               for v in range(m) if v not in (0, h)])
def sgn(q):
    s = 1
    for a in range(len(q)):
        for b in range(a + 1, len(q)):
            if q[a] > q[b]: s = -s
    return s
P = {}
def pref(t, q):  # log of prod_i T t i q[i]
    if (t, q) in P: return P[t, q]
    r = T[t, 0, q[0]] if len(q) == 1 else binop(pref(t, q[:-1]), T[t, len(q) - 1, q[-1]], m, lambda u, w: (u + w) % m)
    P[t, q] = r; return r
for s in itertools.permutations(range(5)):
    if COLS is not None and s[1] not in COLS: continue
    vals = [log2val(binop(D[s[1], t], pref(t, s[2:]), m, lambda u, w: (u + w) % m)) for t in range(4)]
    acc = vals[0]
    for vv in vals[1:]: acc = binop(acc, vv, p, lambda u, w: (u + w) % p)
    cl.append([acc[sgn(s) % p]])
VL = None
if '--l1' in sys.argv:
    for k in range(3):
        EQ = [new() for _ in range(4)]
        for t in range(4):
            for u in range(m): cl.append([-T[t, k, A0][u], -T[t, k, A1][u], EQ[t]])
        for tr in itertools.combinations(range(4), 3): cl.append([-EQ[x] for x in tr])
if VDEP:
    VL = [onehot(m, [0]), onehot(m), onehot(m)]
    for sig in itertools.permutations(VDEP):
        vals = [log2val(binop(VL[t], pref(t, sig), m, lambda a, b: (a + b) % m)) for t in range(3)]
        acc = vals[0]
        for vv in vals[1:]: acc = binop(acc, vv, p, lambda a, b: (a + b) % p)
        cl.append([acc[0]])
pairs = [(j, k) for j, k in itertools.combinations(range(5), 2) if {j, k} != {A0, A1}]
DV = {}
if KERZF or DIMONE:
    for (j, t), lg in D.items(): DV[j, t] = log2val(lg)
    for j, k in pairs:
        w = [binop(DV[j, t], DV[k, t], p, lambda u, v: (u + v) % p) for t in range(4)]
        if KERZF:
            for r in range(4):
                for s2 in range(4):
                    if r != s2: cl.append([-w[r][0], w[s2][0]])
        if DIMONE:  # u zero-free, u0 = 1, M_S u = 0, w = lam u
            S = [c for c in range(5) if c not in (j, k)]
            U = [onehot(m, [0])] + [onehot(m) for _ in range(3)]
            for sig in itertools.permutations(S):
                vals = [log2val(binop(U[t], pref(t, sig), m, lambda a, b: (a + b) % m)) for t in range(4)]
                acc = vals[0]
                for vv in vals[1:]: acc = binop(acc, vv, p, lambda a, b: (a + b) % p)
                cl.append([acc[0]])
            lam = onehot(p)  # value one-hot incl 0
            UV = [log2val(U[t]) for t in range(4)]
            for t in range(4):
                prod = binop(lam, UV[t], p, lambda a, b: a * b % p)
                for x in range(p): cl.append([-prod[x], w[t][x]])
if '--decode' in sys.argv:
    pos = set()
    for line in open(sys.argv[sys.argv.index('--decode') + 1]):
        if line.startswith('v '): pos |= {int(x) for x in line.split()[1:] if int(x) > 0}
    val = lambda lg: pow(g, next(u for u in range(m) if lg[u] in pos), p)
    Tv = [[[val(T[t, i, j]) for j in range(5)] for i in range(3)] for t in range(4)]
    Dv = [[val(D[j, t]) for t in range(4)] for j in range(5)]
    bad = sum((sum(Dv[s[1]][t] * Tv[t][0][s[2]] * Tv[t][1][s[3]] * Tv[t][2][s[4]] for t in range(4)) - sgn(s)) % p != 0
              for s in itertools.permutations(range(5)) if COLS is None or s[1] in COLS)
    if VDEP:
        Vv = [val(x) for x in VL]
        bad += sum(sum(Vv[t] * Tv[t][0][q[0]] * Tv[t][1][q[1]] * Tv[t][2][q[2]] for t in range(3)) % p != 0 for q in itertools.permutations(VDEP))
    print(json.dumps({'p': p, 'a': [A0, A1], 'T': Tv, 'd': Dv, 'v': Vv if VDEP else None})); print('sum violations', bad)
    sys.exit(0)
with open(out, 'w') as f:
    f.write(f'p cnf {nv} {len(cl)}\n')
    for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
print(f'p={p} a=({A0},{A1}) vdep={VDEP} t000={T000} pm1={PM1} vars {nv} clauses {len(cl)}', file=sys.stderr)

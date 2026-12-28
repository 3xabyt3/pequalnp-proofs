#!/usr/bin/env python3
# tool: exact SAT test of the SEPARATION condition for count forms of sgn on S_n (masked-det s=2): q cell masks B_w such that every even sigma and odd tau differ in some count |sigma cap B_w| != |tau cap B_w| (necessary for sgn = sum_w G_w(|sigma cap B_w|)); UNSAT => m(n) > q exactly. Exact two-way sequential counters on the symmetric differences; optional first-mask symmetry fix (--fix-first-row: mask row 0 sorted is NOT sound, off by default)
# in: n q [--solver cadical153] [--time S]   out: 'SAT masks ...' (re-checked) | 'UNSAT n q' | 'UNKNOWN'
# by: w2 2026-12-28 (58a39e9e34da)
import sys, itertools, argparse, threading
from pysat.solvers import Solver

ap = argparse.ArgumentParser()
ap.add_argument('n', type=int); ap.add_argument('q', type=int)
ap.add_argument('--solver', default='cadical153'); ap.add_argument('--time', type=float, default=280)
a = ap.parse_args(); n, q = a.n, a.q
P = list(itertools.permutations(range(n)))
par = [sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j]) & 1 for p in P]
cells = lambda p: {p[i] * n + i for i in range(n)}
nv = [0]
def new():
    nv[0] += 1; return nv[0]
X = [[new() for _ in range(n * n)] for _ in range(q)]
cls = []

def counter(lits):
    # returns o[v] <-> (at least v+1 of lits), v = 0..len-1, two-way sequential counter
    m = len(lits); prev = []  # prev[v] = at least v+1 among first i
    for i, x in enumerate(lits):
        cur = []
        for v in range(i + 1):
            s = new(); cur.append(s)
            a_ = prev[v] if v < len(prev) else None      # at least v+1 among first i
            b_ = prev[v - 1] if v >= 1 else None          # at least v among first i (v=0: true)
            # s <-> a_ or (b_ and x)
            if a_ is not None:
                cls.append([-a_, s])
            if v == 0:
                cls.append([-x, s])
                cls.append([-s] + ([a_] if a_ is not None else []) + [x])
            else:
                cls.append([-b_, -x, s])
                cls.append([-s] + ([a_] if a_ is not None else []) + [b_])
                cls.append([-s] + ([a_] if a_ is not None else []) + [x])
        prev = cur
    return prev

ev = [s for s in range(len(P)) if par[s] == 0]; od = [s for s in range(len(P)) if par[s] == 1]
npair = 0
for s in ev:
    for t in od:
        A = sorted(cells(P[s]) - cells(P[t])); B = sorted(cells(P[t]) - cells(P[s]))
        ors = []
        for w in range(q):
            oA = counter([X[w][c] for c in A]); oB = counter([X[w][c] for c in B])
            for v in range(len(A)):
                d = new(); ors.append(d)
                cls.append([-d, oA[v], oB[v]]); cls.append([-d, -oA[v], -oB[v]])
        cls.append(ors); npair += 1
print('vars', nv[0], 'clauses', len(cls), 'pairs', npair, flush=True)
S = Solver(name=a.solver, bootstrap_with=cls)
timer = threading.Timer(a.time, lambda: S.interrupt()); timer.start()
r = S.solve_limited(expect_interrupt=True); timer.cancel()
if r is None:
    print('UNKNOWN', n, q, 'time', a.time); sys.exit(2)
if not r:
    print('UNSAT', n, q, '(no separating', q, 'masks => m(n) >', q, ')'); sys.exit(0)
M = set(l for l in S.get_model() if l > 0)
masks = [[1 if X[w][c] in M else 0 for c in range(n * n)] for w in range(q)]
kk = lambda s, w: sum(masks[w][c] for c in cells(P[s]))
ok = all(any(kk(s, w) != kk(t, w) for w in range(q)) for s in ev for t in od)
print('SAT', n, q, 'recheck', ok, 'masks', ' '.join(''.join(map(str, m)) for m in masks))

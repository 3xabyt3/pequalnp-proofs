#!/usr/bin/env python3
# tool: exact per-colour violation table of a 3-wide screen-layout witness (search3c / screen99 JSON format):
#       words with <= 1 blank up to length MAXL; wrong (not clean for c) => z = 0; clean => z != 0.
# in: WITNESS (file with a 'JSON {...}' line or a bare JSON object) [--maxl 3] [--rev 1] [--show 5]
# out: per colour and length: #wrong!=0, #clean==0, first --show failing words; exit 0 iff no violation.
# by: w5 2026-12-21 (a17b0bdc7229)
import json, sys, itertools, argparse

ap = argparse.ArgumentParser()
ap.add_argument('witness'); ap.add_argument('--maxl', type=int, default=3)
ap.add_argument('--rev', type=int, default=1, help='1: right reader B(w1)...B(wn) y (Lean run B y w.reverse)')
ap.add_argument('--show', type=int, default=5)
a = ap.parse_args()
txt = open(a.witness).read()
j = None
for ln in txt.splitlines():
    if ln.startswith('JSON '):
        j = json.loads(ln[5:])
if j is None:
    j = json.loads(txt)

def tb(s):  # 'TTF' / '110' -> list of bool
    return [ch in 'T1' for ch in s]

def mats(side, p):
    N, u, v, A_, B_, h = side['N'], side['u'], side['v'], side['a'], side['b'], side['h']
    def outer(x, y): return [[x[i] * y[k] for k in range(3)] for i in range(3)]
    def add(M, D): return [[M[i][k] + D[i][k] for k in range(3)] for i in range(3)]
    m = {(None, False): N, (None, True): add(N, outer(u, v))}
    for c in range(3):
        F = add(N, outer(A_[c], B_[c]))
        m[(c, False)] = F
        if p[c]:
            T = add(F, outer(u, [v[k] + h[c] * B_[c][k] for k in range(3)]))
        else:
            T = add(F, outer([u[i] + h[c] * A_[c][i] for i in range(3)], v))
        m[(c, True)] = T
    return m

def mv(M, z): return [sum(M[i][k] * z[k] for k in range(3)) for i in range(3)]

MA = mats(j['A'], tb(j['pA'])); MB = mats(j['B'], tb(j['pB']))
x, y, P, Q = j['x'], j['y'], j['P'], j['Q']
letters = [(None, False), (None, True)] + [(c, b) for c in range(3) for b in (False, True)]
def name(e):
    return ('_' if e[0] is None else 'RBG'[e[0]]) + ('+' if e[1] else '-')
bad = 0
for c in range(3):
    for L in range(a.maxl + 1):
        nw = nc = 0; shown = []
        for w in itertools.product(letters, repeat=L):
            if sum(1 for e in w if e[0] is None) > 1:
                continue
            X = x
            for e in w: X = mv(MA[e], X)
            Y = y
            seq = reversed(w) if a.rev else w
            for e in seq: Y = mv(MB[e], Y)
            z = sum(sum(P[c][k][i] * X[i] for i in range(3)) * sum(Q[c][k][i] * Y[i] for i in range(3)) for k in range(2))
            ok = all(e[1] or e[0] == c for e in w)
            if not ok and z != 0:
                nw += 1; shown.append(' '.join(map(name, w)) + f' wrong z={z}')
            if ok and z == 0:
                nc += 1; shown.append(' '.join(map(name, w)) + ' clean z=0')
        bad += nw + nc
        print(f'colour {c} len {L}: wrong!=0 {nw} clean==0 {nc}' + ('' if not shown else ' | ' + '; '.join(shown[:a.show])))
print('VIOLATIONS', bad)
sys.exit(0 if bad == 0 else 1)

# 1cb9aff338bd: ONE weight table for a group of cases: max sum_{E0} p - t, E0 = zero cells minus the two fixed boxes,
# s.t. every allowed closed box load <= 1, p <= 1, and per case k: mass of p on (A_k u B_k u H_k boxes) <= t.
# Then sum_{E_k} p >= value for every case in the group. usage: grouplp.py SEL (all | A=<Amask> | k1,k2,..) [--save F]
import sys, json, numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25
import os
if not os.path.exists('allowed.npz'):
    pc_ = lambda m: bin(m).count('1')
    bl_ = np.array([b for b in ag25.blocks() if not b[0] >> 8 & 1], np.int64)
    np.savez('allowed.npz', R=((bl_[:, :1] >> np.arange(25)) & 1).astype(np.float32), C=((bl_[:, 1:] >> np.arange(30)) & 1).astype(np.float32))
d = np.load('allowed.npz'); R = d['R']; C = d['C']
c = lambda A: sum(1 << j for j in range(30) if all(not (ag25.M[i] >> j & 1) for i in ag25.bits(A)))
cases = json.load(open('cases.json')); sel = sys.argv[1]
if sel == 'all': ks = list(range(len(cases)))
elif sel.startswith('A='): ks = [k for k, cs in enumerate(cases) if cs[0] == int(sel[2:])]
else: ks = list(map(int, sel.split(',')))
def boxmask(U):
    m = np.zeros((25, 30), bool); cu = c(U)
    for i in ag25.bits(U):
        for j in ag25.bits(cu): m[i, j] = True
    return m
fx = boxmask(sum(1 << i for i in (0,1,5,6,13,23))) | boxmask(sum(1 << i for i in (2,3,5,6)))
Z = np.array([[not (ag25.M[i] >> j & 1) for j in range(30)] for i in range(25)])
E0 = Z & ~fx; ci, cj = np.nonzero(E0); n = len(ci); idx = {(i, j): t for t, (i, j) in enumerate(zip(ci, cj))}
bm = {}
caserows = set()
for k in ks:
    m = np.zeros((25, 30), bool)
    for U in cases[k]:
        if U not in bm: bm[U] = boxmask(U)
        m |= bm[U]
    caserows.add(tuple(np.nonzero((m & E0)[ci, cj])[0]))
caserows = list(caserows)
Em = E0.astype(np.float32); act = np.where(((R @ Em) * C).sum(1) > 0)[0]
S = set(act[np.argsort(-((R[act] @ Em) * C[act]).sum(1))[:1500]].tolist()); it = 0
while True:
    it += 1; Lr = sorted(S)
    Ab = sp.csr_matrix(np.hstack([R[Lr][:, ci] * C[Lr][:, cj], np.zeros((len(Lr), 1), np.float32)]))
    rows = []; 
    for cr in caserows:
        v = np.zeros(n + 1, np.float32); v[list(cr)] = 1; v[n] = -1; rows.append(v)
    Am = sp.vstack([Ab, sp.csr_matrix(np.array(rows))])
    obj = -np.ones(n + 1); obj[n] = 1
    res = linprog(obj, A_ub=Am, b_ub=np.r_[np.ones(len(Lr)), np.zeros(len(caserows))], bounds=[(0, 1)] * n + [(0, None)], method='highs')
    V = np.zeros((25, 30)); V[ci, cj] = res.x[:n]
    load = ((R[act] @ V) * C[act]).sum(1)
    print(' it', it, len(Lr), round(-res.fun, 4), 't', round(res.x[n], 3), 'maxload', round(float(load.max()), 3), flush=True)
    if load.max() <= 1 + 1e-7: break
    bad = load > 1 + 1e-7; S |= set(act[bad][np.argsort(-load[bad])[:3000]].tolist())
print('GROUP', sel[:40], 'cases', len(ks), 'distinct', len(caserows), 'value', round(-res.fun, 4))
if '--save' in sys.argv: np.save(sys.argv[sys.argv.index('--save') + 1], V)
print('RESULT', sel, len(ks), round(-res.fun, 4), 'OK' if -res.fun > 9.03 else 'LOW')

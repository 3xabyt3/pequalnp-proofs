# 1cb9aff338bd: per case k, LP max sum p over E_k s.t. every allowed closed box (8 not in rows; rows <= 7 or cols <= 6) has
# load <= 1 (row generation over all 360,905 closed boxes). usage: lpcase.py k1,k2,... -> 'k value iters' ; saves P_k.npy
import sys, json, numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25
pc = lambda m: bin(m).count('1')
import os
if not os.path.exists('allowed.npz'):
    bl = np.array([b for b in ag25.blocks() if not b[0] >> 8 & 1 and (pc(b[0]) <= 7 or pc(b[1]) <= 6)], np.int64)
    R = ((bl[:, :1] >> np.arange(25)) & 1).astype(np.float32); C = ((bl[:, 1:] >> np.arange(30)) & 1).astype(np.float32)
    np.savez('allowed.npz', R=R, C=C)
import os
if not os.path.exists('allowed.npz'):
    pc_ = lambda m: bin(m).count('1')
    bl_ = np.array([b for b in ag25.blocks() if not b[0] >> 8 & 1], np.int64)
    np.savez('allowed.npz', R=((bl_[:, :1] >> np.arange(25)) & 1).astype(np.float32), C=((bl_[:, 1:] >> np.arange(30)) & 1).astype(np.float32))
d = np.load('allowed.npz'); R = d['R']; C = d['C']
c = lambda A: sum(1 << j for j in range(30) if all(not (ag25.M[i] >> j & 1) for i in ag25.bits(A)))
cases = json.load(open('cases.json'))
L0 = [sum(1 << i for i in (0,1,5,6,13,23)), sum(1 << i for i in (2,3,5,6))]
for k in map(int, sys.argv[1].split(',')):
    A, B, H = cases[k]
    cov = np.zeros((25, 30), bool)
    for U in L0 + [A, B, H]:
        cu = c(U)
        for i in ag25.bits(U):
            for j in ag25.bits(cu): cov[i, j] = True
    Em = np.array([[not (ag25.M[i] >> j & 1) and not cov[i, j] for j in range(30)] for i in range(25)], np.float32)
    ci, cj = np.nonzero(Em)
    act = np.where(((R @ Em) * C).sum(1) > 0)[0]
    S = set(act[np.argsort(-((R[act] @ Em) * C[act]).sum(1))[:1500]].tolist()); it = 0
    while True:
        it += 1; Lr = sorted(S)
        Am = sp.csr_matrix(R[Lr][:, ci] * C[Lr][:, cj])
        res = linprog(-np.ones(len(ci)), A_ub=Am, b_ub=np.ones(len(Lr)), bounds=(0, 1), method='highs')
        V = np.zeros((25, 30)); V[ci, cj] = res.x
        load = ((R[act] @ V) * C[act]).sum(1)
        print(" it", it, len(Lr), round(-res.fun, 4), round(float(load.max()), 3), flush=True)
        if load.max() <= 1 + 1e-7: break
        bad = load > 1 + 1e-7; S |= set(act[bad][np.argsort(-load[bad])[:3000]].tolist())
    np.save('P_%d.npy' % k, V)
    print(k, round(-res.fun, 4), it, len(Em.nonzero()[0]), flush=True)

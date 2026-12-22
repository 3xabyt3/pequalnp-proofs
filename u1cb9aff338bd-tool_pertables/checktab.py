# 1cb9aff338bd: exact integer check of per-A tables: T = floor(V * S) on E0 cells (S = 100000 * (1 - 1e-6) scale),
# max load over ALL closed boxes avoiding row 8 <= 100000 (integer), and for every case of A: sum over E_k >= 902001.
# usage: checktab.py [A masks... | all-done]  -> 'A ok|FAIL maxload minsum'
import sys, json, glob, os, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25
import os
if not os.path.exists('allowed.npz'):
    bl_ = np.array([b for b in ag25.blocks() if not b[0] >> 8 & 1], np.int64)
    np.savez('allowed.npz', R=((bl_[:, :1] >> np.arange(25)) & 1).astype(np.float32), C=((bl_[:, 1:] >> np.arange(30)) & 1).astype(np.float32))
d = np.load('allowed.npz'); R = d['R'].astype(np.int64); C = d['C'].astype(np.int64)
c = lambda A: sum(1 << j for j in range(30) if all(not (ag25.M[i] >> j & 1) for i in ag25.bits(A)))
def box(U):
    m = np.zeros((25, 30), bool); cu = c(U)
    for i in ag25.bits(U):
        for j in ag25.bits(cu): m[i, j] = True
    return m
fx = box(sum(1 << i for i in (0,1,5,6,13,23))) | box(sum(1 << i for i in (2,3,5,6)))
Z = np.array([[not (ag25.M[i] >> j & 1) for j in range(30)] for i in range(25)]); E0 = Z & ~fx
cases = json.load(open('cases.json'))
As = [int(os.path.basename(f)[2:-4]) for f in glob.glob('tabs/T_*.npy')] if sys.argv[1:] == ['all-done'] else list(map(int, sys.argv[1:]))
for A in sorted(As):
    V = np.load('tabs/T_%d.npy' % A); T = np.floor(V * 100000 * (1 - 1e-6)).astype(np.int64) * E0
    ml = int(((R @ T) * C).sum(1).max())
    ms = min(int((T * (E0 & ~box(a) & ~box(b) & ~box(h))).sum()) for a, b, h in cases if a == A)
    print(A, 'ok' if ml <= 100000 and ms >= 902001 else 'FAIL', ml, ms, flush=True)

# tool: F-1 benchmark (c89c3195970c): build the c89c cover model exactly as c89c_retest/retest_highs.py, check model hash, save npz
# in: OUT.npz   out: npz with bsz, is69, csc indptr/indices of the 600 cover rows, kA, blocks (P, L), idx69 (indices of the 1000 6x9 blocks)
# by: linux 2026-12-21 (F-1 subagent; model code copied from work/scratch/linux/c89c_retest/retest_highs.py)
import sys, hashlib, numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import ag25
from scipy.sparse import csr_matrix
pc = lambda m: bin(m).count('1')
bl = [b for b in ag25.blocks() if pc(b[1]) <= 9]
nb = len(bl)
cell = {}
for i in range(25):
    for j in range(30):
        if ag25.ZROW[i] >> j & 1: cell[i * 30 + j] = len(cell)
rows, cols = [], []
for k, (P, Lm) in enumerate(bl):
    ps = [i for i in range(25) if P >> i & 1]; ls = [j for j in range(30) if Lm >> j & 1]
    for i in ps:
        for j in ls: rows.append(cell[i * 30 + j]); cols.append(k)
nc = len(cell)
is69 = np.array([1.0 if pc(P) == 6 and pc(Lm) == 9 else 0.0 for P, Lm in bl])
bsz = np.array([float(pc(Lm)) for P, Lm in bl])
Cov = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(nc, nb))
kA = bl.index(ag25.A)
h = hashlib.sha256(np.r_[bsz, is69, Cov.indices, Cov.indptr].tobytes()).hexdigest()[:16]
print('blocks', nb, 'cells', nc, 'nnz', Cov.nnz, 'model hash', h, 'fixed A index', kA, '6x9', int(is69.sum()), flush=True)
assert h == 'ce0201b3ee9f20c7', h
Cc = Cov.tocsc()
np.savez(sys.argv[1], bsz=bsz, is69=is69, indptr=Cc.indptr.astype(np.int64), indices=Cc.indices.astype(np.int32), nc=nc, kA=kA,
         P=np.array([b[0] for b in bl], np.int64), L=np.array([b[1] for b in bl], np.int64), idx69=np.flatnonzero(is69))
print('saved', sys.argv[1])

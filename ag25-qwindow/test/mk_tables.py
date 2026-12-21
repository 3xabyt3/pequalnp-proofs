#!/usr/bin/env python3
"""mk_tables.py K_IDS...: s128f test tables. Cell-only integer tables p = floor(10000 * x_cells) from
work/scratch/w6/s128f/xsfg/x_<k>.npy, window table Wq = indicator of d (d = D \\ B s, as census.py),
and a Python check over all free closed blocks (1 not in w): q(w) <= 50  ->  load_p(w) <= 10000.
Writes data/p_<k>.json and data/q.json."""
import sys, os, json, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lib')); import ag25 as g
S128 = os.environ.get('S128', 's128f')
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
K = 10000; QC = 50
def B(P, L): return {(i, j) for i in g.bits(P) if i != 1 for j in g.bits(L)}
Zc = {(i, j) for i in range(25) if i != 1 for j in range(30) if g.ZROW[i] >> j & 1}
a = g.box(g.mk([0, 1, 5, 6, 13, 23])); b = g.box(g.mk([1, 3, 7]))
D = Zc - B(*a) - B(*b)
P = g.mk([1, 2, 4, 10, 11, 15, 22, 24]); s = (P, g.cols(P))
d = D - B(*s); dl = sorted(d); nd = len(dl)
print('|d|', nd)
json.dump({f'{i},{j}': 1 for (i, j) in dl}, open(os.path.join(OUT, 'q.json'), 'w'))
BL = g.blocks(); free = [bl for bl in BL if not bl[0] >> 1 & 1]
# incidence (block x cell of d) as sparse lists
dix = {c: n for n, c in enumerate(dl)}
rowsI = []; colsI = []
for r, (P_, L_) in enumerate(free):
    for i in g.bits(P_):
        for j in g.bits(L_):
            n = dix.get((i, j))
            if n is not None:
                rowsI.append(r); colsI.append(n)
from scipy.sparse import csr_matrix
A = csr_matrix((np.ones(len(rowsI), dtype=np.int64), (rowsI, colsI)), shape=(len(free), nd))
qv = np.asarray(A.sum(1)).ravel()
el = qv <= QC
print('free blocks', len(free), 'eligible (q<=50)', int(el.sum()))
for k in sys.argv[1:]:
    x = np.load(os.path.join(S128, 'xsfg', f'x_{k}.npy'))
    xc = np.clip(x[:nd], 0, None)
    p = np.floor(K * xc + 1e-9).astype(np.int64)
    ld = A @ p
    mel = int(ld[el].max()); mall = int(ld.max()); nover = int((ld[~el] > K).sum())
    print(f'k={k}: len(x)={len(x)} max cell {p.max()} nonzero {int((p > 0).sum())}; max load eligible {mel} '
          f'(cap {K}) {"OK" if mel <= K else "FAIL"}; max load all free {mall}; q>50 blocks over cap {nover}')
    json.dump({f'{i},{j}': int(p[n]) for n, (i, j) in enumerate(dl) if p[n] > 0},
              open(os.path.join(OUT, f'p_{k}.json'), 'w'))

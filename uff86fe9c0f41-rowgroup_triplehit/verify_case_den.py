# EXACT (integer/rational) re-check of a saved ROW group certificate rowgroup_W*.npz, no LP solver.
# Rounds y >= 0 down and sigma (row weights om) to multiples of 1/DEN, recomputes in exact integers:
#   mu   = max load over ALL closed boxes of pool(W0, {0,1})   (load(S) = sum_{zero cells (i,j) of S} (y_ij + sigma_i))
#   beta = max load over ALL closed hits S ⊇ {0,1}, 2 ∈ cols S, W0 ⊆ cols S
#   alpha_i = min_{W=0..48} (F(W) + sigma_i W)  (F = rowf.F, exact Fraction: best ROW term with multiplicity <= 3)
#   V = sum alpha + 24 sum sigma - 9 sum_{i in A} sigma_i + sum_F y - 2 beta - 11 mu ;  V > 14 => no config with W ⊇ W0.
# usage: verify_case.py rowgroup_W2_4_7_8_12.npz [...]
import sys
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from common import Z, Rb, Cb, nr, nc, Arows, Am, F, pool_mask
from rowf import F as Frow
import os; DEN = int(os.environ.get("DEN", 10**6))
FW = [Frow(W) for W in range(49)]
R64 = Rb.astype(np.int64); C64 = Cb.astype(np.int64)
for fn in sys.argv[1:]:
    d = np.load(fn)
    W0 = [int(x) for x in fn.split('rowgroup_W')[1].split('.npz')[0].split('_')]
    y = np.floor(np.clip(d['y'], 0, None) * DEN).astype(np.int64) * F          # integers, y/DEN
    sig = np.round(d['om'] * DEN).astype(np.int64)                             # sigma_i/DEN
    Wt = y + sig[:, None] * Z.astype(np.int64)                                  # exact integer cell weights (zero cells only)
    ld = (R64 * (C64 @ Wt.T)).sum(1)                                            # exact loads of all 360,905 closed boxes
    pool = pool_mask(W0, [0, 1]); Wm = np.zeros(30, bool); Wm[W0] = True
    hits = Rb[:, [0, 1]].all(1) & Cb[:, 2] & Cb[:, Wm].all(1) & (nr >= 2)
    mu = int(ld[pool].max()); beta = int(ld[hits].max())
    alpha = [min(FW[W] + Fr(int(s), DEN) * W for W in range(49)) for s in sig]
    V = sum(alpha) + Fr(24 * int(sig.sum()) - 9 * int(sig[Arows].sum()) + int(y.sum()) - 2 * beta - 11 * mu, DEN)
    print('W0', W0, 'pool', int(pool.sum()), 'hits', int(hits.sum()), 'mu %.6f beta %.6f' % (mu / DEN, beta / DEN),
          'V = %.6f' % float(V), 'EXACT >14' if V > 14 else 'FAIL', flush=True)

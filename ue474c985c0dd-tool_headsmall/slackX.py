# e474c985c0dd (head box X with 2-3 columns): for every X, exact column slack 99 - sum_j m_j(X) and row slack 66 - sum_i m_i(X)
# of the all-6x9 subcase (11 ovals + X): m = min #ovals through the line covering what A, B, X leave. out: key area cs rs
import sys, itertools, numpy as np; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25
ov = [b for b in ag25.blocks() if ag25.area(b) == 54]
Ac = ag25.mk([2,4,7,8,12,19,23,24,28]); Bc = ag25.mk([0,3,4,7,8,11,14,17,18,20,21,22,25,28,29])
fixed = [(ag25.rows(Ac), Ac), (ag25.rows(Bc), Bc)]
def closure(T, ms):
    n = len(T); full = (1 << n) - 1
    if n == 0: return 0
    R = np.zeros(1 << n, dtype=bool); R[0] = True; k = 0
    while not R[full]:
        idx = np.nonzero(R)[0]; NR = R.copy()
        for m in ms: NR[idx | m] = True
        R = NR; k += 1
    return k
def colmin(j, extra):
    cov = extra
    for r, c in fixed:
        if c >> j & 1: cov |= r
    T = [i for i in range(25) if not ag25.M[i] >> j & 1 and not cov >> i & 1]; pos = {i: k for k, i in enumerate(T)}
    return closure(T, sorted({sum(1 << pos[i] for i in ag25.bits(r) if i in pos) for r, c in ov if c >> j & 1}))
# rows: needed columns of row i; minimal leftover sets after 1 or 2 ovals through i
need = {}
for i in range(25):
    cov = 0
    for r, c in fixed:
        if r >> i & 1: cov |= c
    need[i] = sum(1 << j for j in range(30) if not ag25.M[i] >> j & 1 and not cov >> j & 1)
ovr = {i: [c for r, c in ov if r >> i & 1] for i in range(25)}
mr0 = {}; left1 = {}; left2 = {}
for i in range(25):
    N = need[i]; cs = ovr[i]
    left1[i] = {N & ~c for c in cs}
    left2[i] = {N & ~(a | b) for a, b in itertools.combinations(cs, 2)}
    mr0[i] = 1 if 0 in left1[i] else 2 if 0 in left2[i] else 3   # >= 3 checked below
def rowmin(i, xc):
    if any(L & ~xc == 0 for L in left1[i]): return 0 if need[i] & ~xc == 0 else 1
    if any(L & ~xc == 0 for L in left2[i]): return 2
    return 3
mc = [colmin(j, 0) for j in range(30)]
print('base cols', sum(mc), 'base rows', sum(mr0.values()), file=sys.stderr)
for r, c in sorted(ag25.blocks(), key=lambda b: b[1]):
    nc = bin(c).count('1')
    if not 2 <= nc <= 3: continue
    cs = 99 - sum(mc) + sum(mc[j] - colmin(j, r) for j in ag25.bits(c))
    rs = 66 - sum(mr0.values()) + sum(mr0[i] - rowmin(i, c) for i in ag25.bits(r))
    print(c, ag25.area((r, c)), cs, rs)

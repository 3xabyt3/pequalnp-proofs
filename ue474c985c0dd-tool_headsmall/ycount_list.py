# e474c985c0dd mixed case, one non-6x9 box Y of a given shape fixed: rows give 66 + (r_Y - 6) incidences; point i needs
# >= m_i(X) (exact 6x9 minimum) if i not in Y, else >= 1 + ceil(|N_i minus cols Y| / 9). Counts (X, Y) pairs surviving.
# columns alike (/6, 99 + c_Y - 9). usage: ycount.py slackX.py AREA R C
import sys, itertools, numpy as np
exec(open(sys.argv[1]).read().split("mc = [colmin(j, 0)")[0])
xa, R_, C_ = map(int, sys.argv[2:5])
bl = ag25.blocks()
Ys = [b for b in bl if bin(b[0]).count('1') == R_ and bin(b[1]).count('1') == C_]
tot = surv = 0; out = []
mc0 = [colmin(j, 0) for j in range(30)]
for r, c in bl:
    if not 2 <= bin(c).count('1') <= 3 or ag25.area((r, c)) != xa: continue
    rm = [rowmin(i, c) if r >> i & 1 else mr0[i] for i in range(25)]
    cm = [colmin(j, r) if c >> j & 1 else mc0[j] for j in range(30)]
    Tj = []
    for j in range(30):
        cov = r if c >> j & 1 else 0
        for fr, fc in fixed:
            if fc >> j & 1: cov |= fr
        Tj.append(sum(1 << i for i in range(25) if not ag25.M[i] >> j & 1 and not cov >> i & 1))
    Ni = [need[i] & ~(c if r >> i & 1 else 0) for i in range(25)]
    for yr, yc in Ys:
        if yc <= c: continue          # key order: Y after X
        tot += 1
        L = sum(1 + -(-bin(Ni[i] & ~yc).count('1') // 9) if yr >> i & 1 else rm[i] for i in range(25))
        if L > 66 + R_ - 6: continue
        Lc = sum(1 + -(-bin(Tj[j] & ~yr).count('1') // 6) if yc >> j & 1 else cm[j] for j in range(30))
        if Lc <= 99 + C_ - 9: surv += 1; out.append((c, yc, 66 + R_ - 6 - L, 99 + C_ - 9 - Lc)); print('SURV', c, yr, yc, flush=True)
print('area', xa, 'shape %dx%d' % (R_, C_), 'pairs', tot, 'survive row count', surv)
for t in out[:5]: print(*t)

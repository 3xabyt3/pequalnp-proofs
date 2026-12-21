# e474c985c0dd: exact point/line counting for (X, Y) pairs (lines 'SURV xkey yrows ycols'): 6x9 minima with A, B, X, Y fixed,
# 10 ovals give 60 point / 90 line incidences. Prints per pair 'xkey yrows ycols rs cs' and a final tally.
import sys, itertools, numpy as np
exec(open(sys.argv[1]).read().split("mc = [colmin(j, 0)")[0])
bl = {b[1]: b for b in ag25.blocks()}; mc0 = [colmin(j, 0) for j in range(30)]
cl = op = 0
for line in open(sys.argv[2]):
    _, xk, yr, yc = line.split(); xk, yr, yc = int(xk), int(yr), int(yc); r, c = bl[xk]
    rs = 60 - sum(rowmin(i, (c if r >> i & 1 else 0) | (yc if yr >> i & 1 else 0)) if (r | yr) >> i & 1 else mr0[i] for i in range(25))
    cs = 90 - sum(colmin(j, (r if c >> j & 1 else 0) | (yr if yc >> j & 1 else 0)) if (c | yc) >> j & 1 else mc0[j] for j in range(30)) if rs >= 0 else -99
    if rs < 0 or cs < 0: cl += 1
    else: op += 1
    print(xk, yr, yc, rs, cs, flush=True)
print('TALLY closed', cl, 'open', op)

# e474c985c0dd: one (X, Y) pair fixed: exact 6x9 point / line minima with A, B, X, Y fixed, 10 ovals -> caps (min + slack).
# usage: ypair.py slackX.py XKEY YROWS YCOLS -> 'Xcols Yrows:Ycols rs cs rowmax colmax'
import sys, itertools, numpy as np
exec(open(sys.argv[1]).read().split("mc = [colmin(j, 0)")[0])
xk, yr, yc = map(int, sys.argv[2:5]); r, c = [b for b in ag25.blocks() if b[1] == xk][0]
rm = [rowmin(i, (c if r >> i & 1 else 0) | (yc if yr >> i & 1 else 0)) for i in range(25)]
cm = [colmin(j, (r if c >> j & 1 else 0) | (yr if yc >> j & 1 else 0)) for j in range(30)]
rs = 60 - sum(rm); cs = 90 - sum(cm)
f = lambda m: ','.join(map(str, ag25.bits(m)))
print(f(c), f(yr) + ':' + f(yc), rs, cs, ';'.join('%d:%d' % (i, rm[i] + rs) for i in range(25)), ';'.join('%d:%d' % (j, cm[j] + cs) for j in range(30)))

# e474c985c0dd mixed subcases, counting only: for every head box X and every multiset P of non-6x9 shapes (1-3 boxes, deficit sum
# <= x-26), multiplicity-aware incidence bounds over the 11 other boxes: row i lies in >= L_i of them, L_i = min( exact 6x9 minimum
# with X (Q empty); a non-6x9 box b only in its r_b rows: total drop <= top sum(r_b) of max over nonempty sub-multisets Q of P through row i of |Q| + ceil((n_i - sum_Q c)^+ / 9) ), n_i = row i's
# zero columns left by A, B, X; rows give 66 + sum_P (r-6) incidences. Columns alike (rows of boxes, /6, 99 + sum_P (c-9)).
# xp.py: one (KEY, PATTERN 'RxC+RxC') -> cols rs cs row-max col-max shapes (for enc.py). Prints per (X,P): key x P rowslack colslack ; slack < 0 = closed by counting.
import sys, itertools, numpy as np; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25
exec(open(sys.argv[1]).read().split("mc = [colmin(j, 0)")[0].split('# rows: needed')[0])   # ov, fixed, closure, colmin from slackX.py
exec('# rows' + open(sys.argv[1]).read().split("mc = [colmin(j, 0)")[0].split('# rows')[1])
bl = ag25.blocks(); sh = lambda b: (bin(b[0]).count('1'), bin(b[1]).count('1'))
shapes = sorted({sh(b) for b in bl if 41 <= ag25.area(b) < 54})
pats = {}
for D in ():
    pats[D] = [P for k in (1, 2, 3) for P in itertools.combinations_with_replacement(shapes, k) if sum(54 - r * c for r, c in P) <= D]
def subQ(P):
    out = set()
    for k in range(1, len(P) + 1):
        for Q in itertools.combinations(P, k): out.add(Q)
    return out
ceil = lambda a, b: -(-max(0, a) // b)
mc0 = [colmin(j, 0) for j in range(30)]
key = int(sys.argv[2]); P = tuple(tuple(map(int, t.split('x'))) for t in sys.argv[3].split('+'))
r, c = [b for b in bl if b[1] == key][0]
rm = [rowmin(i, c) if r >> i & 1 else mr0[i] for i in range(25)]
cm = [colmin(j, r) if c >> j & 1 else mc0[j] for j in range(30)]
nr = [bin(need[i] & ~(c if r >> i & 1 else 0)).count('1') for i in range(25)]
ncl = []
for j in range(30):
    cov = r if c >> j & 1 else 0
    for fr, fc in fixed:
        if fc >> j & 1: cov |= fr
    ncl.append(sum(1 for i in range(25) if not ag25.M[i] >> j & 1 and not cov >> i & 1))
Qs = subQ(P)
Dr = sorted((max(0, max(rm[i] - len(Q) - ceil(nr[i] - sum(q[1] for q in Q), 9) for Q in Qs)) for i in range(25)), reverse=True)
Dc = sorted((max(0, max(cm[j] - len(Q) - ceil(ncl[j] - sum(q[0] for q in Q), 6) for Q in Qs)) for j in range(30)), reverse=True)
rs = 66 + sum(q[0] - 6 for q in P) - sum(rm) + sum(Dr[:sum(q[0] for q in P)])
cs = 99 + sum(q[1] - 9 for q in P) - sum(cm) + sum(Dc[:sum(q[1] for q in P)])
from collections import Counter
print(','.join(map(str, ag25.bits(c))), rs, cs, ';'.join('%d:%d' % (i, rm[i] + rs) for i in range(25)), ';'.join('%d:%d' % (j, cm[j] + cs) for j in range(30)), ','.join('%dx%d:%d' % (q[0], q[1], n) for q, n in Counter(P).items()))

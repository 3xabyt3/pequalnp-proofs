#!/usr/bin/env python3
# tool: CNF 'choose <= K boxes from a POOL (per-class at-most counts) so that, with FIXED boxes, every zero cell of the AG25
#       table is covered and every row / column lies in >= DEG boxes' (selection encoding: one var per pool box; Sinz
#       sequential counters; no pysat needed). Monotone, so '<= K' = 'exactly K' for UNSAT purposes.
# in: python3 -I encode_box_selection_cnf.py OUT.cnf --pool ovals|area:A1,A2,.. [--class 'areas:max;areas:max' ...]
#       --fixed 'ROWS:COLS;COLS;...' (COLS alone = closed box) --K 12 --deg 3 [--target-cols ..] ; ROWS/COLS = comma lists
# out: OUT.cnf + OUT.cnf.map (one line per pool var: var rows cols) ; prints vars/clauses
# by: w5 2026-12-21 (0d75d8f10c00, 12-oval case of 4cc1114192a4)
import sys, argparse
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import ag25  # noqa: E402


class CNF:
    def __init__(self):
        self.n = 0; self.cl = []

    def new(self):
        self.n += 1; return self.n

    def add(self, c):
        self.cl.append(c)

    def atmost(self, xs, k):            # Sinz sequential counter: sum xs <= k
        n = len(xs)
        if k >= n: return
        if k == 0:
            for x in xs: self.add([-x])
            return
        s = [[self.new() for _ in range(k)] for _ in range(n - 1)]
        self.add([-xs[0], s[0][0]])
        for j in range(1, k): self.add([-s[0][j]])
        for i in range(1, n - 1):
            self.add([-xs[i], s[i][0]]); self.add([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.add([-xs[i], -s[i - 1][j - 1], s[i][j]]); self.add([-s[i - 1][j], s[i][j]])
            self.add([-xs[i], -s[i - 1][k - 1]])
        self.add([-xs[n - 1], -s[n - 2][k - 1]])

    def atleast(self, xs, k):           # counter r[i][j] = 'at least j of xs[:i+1]', j = 1..k
        if k <= 0: return
        n = len(xs)
        if n < k: self.add([]); return
        prev = None
        for i in range(n):
            cur = [self.new() for _ in range(k)]
            for j in range(k):          # cur[j] (>= j+1 of first i+1) -> prev[j] or (x_i and prev[j-1])
                if prev is None:
                    if j == 0: self.add([-cur[0], xs[i]])
                    else: self.add([-cur[j]])
                else:
                    self.add([-cur[j], prev[j], xs[i]])
                    if j > 0: self.add([-cur[j], prev[j], prev[j - 1]])
            prev = cur
        self.add([prev[k - 1]])

    def regs(self, xs, kmax):           # r[k-1] -> 'at least k of xs' (one direction, enough for y -> h >= k)
        prev = None
        for i in range(len(xs)):
            cur = [self.new() for _ in range(kmax)]
            for j in range(kmax):
                if prev is None:
                    if j == 0: self.add([-cur[0], xs[i]])
                    else: self.add([-cur[j]])
                else:
                    self.add([-cur[j], prev[j], xs[i]])
                    if j > 0: self.add([-cur[j], prev[j], prev[j - 1]])
            prev = cur
        if prev is None:
            prev = [self.new() for _ in range(kmax)]
            for v in prev: self.add([-v])
        return prev

    def write(self, f):
        with open(f, 'w') as o:
            o.write('p cnf %d %d\n' % (self.n, len(self.cl)))
            for c in self.cl: o.write(' '.join(map(str, c)) + ' 0\n')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out'); ap.add_argument('--pool', default='ovals')
    ap.add_argument('--class', dest='cls', action='append', default=[], help="'a1,a2:max' at-most count per area set")
    ap.add_argument('--fixed', default=''); ap.add_argument('--K', type=int, required=True)
    ap.add_argument('--deg', type=int, default=3)
    ap.add_argument('--q-min', type=int, default=0, help='q = sum over cells (h-1)(h-2) >= Q (h counts fixed boxes too); sound '
                    'relaxation: levels h>=3,4,5 weights 2,4,6, any cell with h >= 6 satisfies it alone')
    ap.add_argument('--rows-h3', type=int, default=0, help='>= N rows with a cell of h >= 3')
    ap.add_argument('--exists-h4', action='store_true', help='some cell with h >= 4')
    ap.add_argument('--key-min', type=int, default=-1, help='pool boxes only with column-mask key > KEY (statement key order)')
    ap.add_argument('--shapes', default='', help="'RxC:n,...' pool = 6x9 ovals + boxes of these shapes, at most n of each")
    ap.add_argument('--row-max', default='', help="'i:m;...' at most m pool boxes through row i")
    ap.add_argument('--col-max', default='', help="'j:m;...' at most m pool boxes through column j")
    ap.add_argument('--deficit-max', type=int, default=-1, help='sum over chosen pool boxes of (54-area) <= D')
    a = ap.parse_args()
    bl = ag25.blocks()
    if a.pool == 'ovals': areas = {54}
    else: areas = set(int(x) for x in a.pool.split(':')[1].split(','))
    shp = {}
    for t in [p for p in a.shapes.split(',') if p]:
        rc, n = t.split(':'); r_, c_ = rc.split('x'); shp[(int(r_), int(c_))] = int(n)
    shape = lambda b: (bin(b[0]).count('1'), bin(b[1]).count('1'))
    if shp: pool = [b for b in bl if (ag25.area(b) == 54 or shape(b) in shp) and b[1] > a.key_min]
    else: pool = [b for b in bl if ag25.area(b) in areas and b[1] > a.key_min]
    fixed = []
    for part in [p for p in a.fixed.split(';') if p]:
        if ':' in part: r, c = part.split(':')
        else: r, c = None, part            # column set only: rows = all rows zero on those columns (closed box)
        cm = ag25.mk([int(x) for x in c.split(',')])
        fixed.append((ag25.mk([int(x) for x in r.split(',')]) if r else ag25.rows(cm), cm))
    R = lambda b: b[0]; C = lambda b: b[1]
    cnf = CNF(); x = [cnf.new() for _ in pool]
    cnf.atmost(x, a.K)
    for sp_, n_ in shp.items():
        cnf.atmost([x[k] for k, b in enumerate(pool) if shape(b) == sp_], n_)
    for spec in [p for p in a.row_max.split(';') if p]:
        i, m = map(int, spec.split(':')); cnf.atmost([x[k] for k, b in enumerate(pool) if R(b) >> i & 1], m)
    for spec in [p for p in a.col_max.split(';') if p]:
        j, m = map(int, spec.split(':')); cnf.atmost([x[k] for k, b in enumerate(pool) if C(b) >> j & 1], m)
    if a.deficit_max >= 0:
        lst = []
        for k, b in enumerate(pool): lst += [x[k]] * (54 - ag25.area(b))
        if lst: cnf.atmost(lst, a.deficit_max)
    for spec in a.cls:
        s, m = spec.split(':'); ss = set(int(v) for v in s.split(','))
        cnf.atmost([x[k] for k, b in enumerate(pool) if ag25.area(b) in ss], int(m))
    ncov = 0
    zero = lambda i, j: (ag25.M[i] >> j & 1) == 0
    for i in range(25):
        for j in range(30):
            if not zero(i, j): continue
            if any(R(f) >> i & 1 and C(f) >> j & 1 for f in fixed): continue
            cnf.add([x[k] for k, b in enumerate(pool) if R(b) >> i & 1 and C(b) >> j & 1]); ncov += 1
    for i in range(25):
        need = a.deg - sum(1 for f in fixed if R(f) >> i & 1)
        cnf.atleast([x[k] for k, b in enumerate(pool) if R(b) >> i & 1], need)
    for j in range(30):
        need = a.deg - sum(1 for f in fixed if C(f) >> j & 1)
        cnf.atleast([x[k] for k, b in enumerate(pool) if C(b) >> j & 1], need)
    if a.q_min > 0 or a.rows_h3 > 0 or a.exists_h4:
        Y = {}
        for i in range(25):
            for j in range(30):
                if not zero(i, j): continue
                o = sum(1 for f in fixed if R(f) >> i & 1 and C(f) >> j & 1)
                xs = [x[k] for k, b in enumerate(pool) if R(b) >> i & 1 and C(b) >> j & 1]
                r = cnf.regs(xs, max(1, 6 - o))
                Y[(i, j)] = {}
                for h in (3, 4, 5, 6):
                    y = cnf.new(); Y[(i, j)][h] = y
                    if h - o >= 1: cnf.add([-y, r[h - o - 1]])
        if a.q_min > 0:                 # q/2 = sum (h-1)(h-2)/2 >= ceil(Q/2): y3 x1, y4 x2, y5 x3 (cum 1,3,6) ; y6 saturates
            need = (a.q_min + 1) // 2
            lst = []
            for c in Y: lst += [Y[c][3]] + [Y[c][4]] * 2 + [Y[c][5]] * 3
            rr = cnf.regs(lst, need)
            cnf.add([rr[need - 1]] + [Y[c][6] for c in Y])
        if a.rows_h3 > 0:
            w = []
            for i in range(25):
                wi = cnf.new(); w.append(wi); cnf.add([-wi] + [Y[c][3] for c in Y if c[0] == i])
            cnf.atleast(w, a.rows_h3)
        if a.exists_h4:
            cnf.add([Y[c][4] for c in Y])
    cnf.write(a.out)
    with open(a.out + '.map', 'w') as o:
        for k, b in enumerate(pool):
            o.write('%d %s %s\n' % (x[k], ','.join(map(str, ag25.bits(R(b)))), ','.join(map(str, ag25.bits(C(b))))))
    print('pool', len(pool), 'cover clauses', ncov, 'vars', cnf.n, 'clauses', len(cnf.cl))


if __name__ == '__main__':
    main()

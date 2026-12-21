#!/usr/bin/env python3
# tool: CNF for "K all-zero rectangles (row set x_k x column set y_k) cover every zero cell of a 0/1 table (default the AG25 25x30 pattern) except skip-boxes", with optional maximal-rectangle closure, row/column degree quotas (>= d, with credit from fixed boxes), pins/raw clauses, a "free area >= N" count, and a model decoder/checker
# in: --spec spec.json | --K 14 [--skip 0,1,5,6,13,23] [--style closed|compat] [--deg 3] ... --out f.cnf ; --decode f.cnf.map model.txt   out: f.cnf + f.cnf.map (x/y variable numbers), 'K .. vars .. clauses ..'
# by: linux-harvest-C 2026-12-20 (from w6/pef30/enc_d.py, w6/pa836/enc2.py, w5/pd837/enc.py); w6 2026-12-20 decode reports target_cells cover (map stores them)
"""encode_rect_cover_cnf.py  (python3 -I; stdlib only, self-contained)

Variables: x[k,i] = row i in rectangle k, y[k,j] = column j in rectangle k (numbered x first, then y; aux after).
Table M (25 ints of 30 bits, bit j set = a 1 at (i,j)); zero cells z(i,j) = bit clear.

Spec JSON keys (all optional except K):
  K            number of rectangles
  M            table override (list of row ints) and "ncols" (default 30)
  style        "compat" (only -x[k,i] v -y[k,j] on 1-cells, enc2/pa836 style) or
               "closed" (rectangle = maximal: y[k,j] <-> no 1-cell in column j among chosen rows; x[k,i] v OR y[k,j]
               over the 1-columns of row i; enc_d/pef30 style), "colclosed" (only the column half, pd837 slots).  default compat
  nonempty     true: every rectangle has a row and a column (enc_d does this)
  skip         [{"rows":[..],"cols":[..]|"closure"}, ...]  cells of these boxes are not required to be covered
  cover        false: no cover clauses (default true)
  deg          {"rows":3,"cols":3,"credit_rows":[[rowset],..],"credit_cols":[[colset],..]}  every row p lies in >= rows -
               #credit sets containing p rectangles (sequential counter on negations), same for columns
  fix_rows     {"0":[rows],...}  rectangle k has exactly these rows (units on all x[k,*])
  clauses      raw clauses: lists of literals "x:k:i", "y:k:j", "-x:..", "@name"/"-@name" (aux var, created on first use)
               "cell:k:i:j" is a fresh aux a with a<->x[k,i]&y[k,j] (3 clauses; the literal is the aux)
  atmost       [{"lits":["x:0:*"],"k":6}]   at most k true (sequential counter; * expands over rows / columns)
  atleast      same with "k"
  target_cells [[i,j],..] explicit cells to cover (replaces zeros minus skip); cover_first_unit: unit clause on the first cover aux
  incidence    {"rows":[..],"min":N}  >= N (box, zero cell of these rows) incidences, dp counter (w6/u5737/fable/s4.py)
  union        {"cells":[[i,j]..],"min":N}  >= N of these cells lie in some box, dp counter
  area         {"boxes":[k..all],"excl":[k..],"incl":[k..],"min":N,"cells":"target"}  e_c -> not in any excl rectangle,
               e_c -> in some incl rectangle (aux y_k,c with 2 clauses), at least N of the e_c true (pd837 style)
CLI shortcuts: --K --style --nonempty --skip R[:C] (comma rows; cols = closure) --deg d --out --spec.
Decode: --decode f.cnf.map model.txt (cadical 'v' lines) prints each rectangle, checks all-zero / maximal / cover.
"""
import sys, json, argparse

M0 = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
      138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
      272670800, 553914433, 538452098, 539017476, 541132296, 545392688]


class Enc:
    def __init__(self, spec):
        self.s = spec
        self.M = spec.get('M', M0)
        self.R = len(self.M)
        self.C = spec.get('ncols', 30)
        self.z = lambda i, j: not (self.M[i] >> j) & 1
        self.K = spec['K']
        self.nv = 0
        self.cl = []
        self.aux = {}

    def new(self):
        self.nv += 1
        return self.nv

    def lit(self, t):
        neg = t.startswith('-')
        t = t[1:] if neg else t
        if t.startswith('@'):
            if t not in self.aux:
                self.aux[t] = self.new()
            v = self.aux[t]
        elif t.startswith('cell:'):
            _, k, i, j = t.split(':')
            v = self.new()
            self.cl += [[-v, self.x[int(k), int(i)]], [-v, self.y[int(k), int(j)]],
                        [v, -self.x[int(k), int(i)], -self.y[int(k), int(j)]]]
        else:
            a, k, p = t.split(':')
            v = (self.x if a == 'x' else self.y)[int(k), int(p)]
        return -v if neg else v

    def expand(self, t):
        neg = t.startswith('-')
        u = t[1:] if neg else t
        if u.endswith(':*'):
            a, k, _ = u.split(':')
            n = self.R if a == 'x' else self.C
            return [('-' if neg else '') + '%s:%s:%d' % (a, k, p) for p in range(n)]
        return [t]

    def atmost(self, vs, k):
        n = len(vs)
        if k >= n:
            return
        cl = self.cl
        if k == 0:
            for v in vs:
                cl.append([-v])
            return
        s = {(a, b): self.new() for a in range(n) for b in range(1, k + 1)}
        for a in range(n):
            cl.append([-vs[a], s[a, 1]])
            if a > 0:
                for b in range(1, k + 1):
                    cl.append([-s[a - 1, b], s[a, b]])
                for b in range(2, k + 1):
                    cl.append([-vs[a], -s[a - 1, b - 1], s[a, b]])
                cl.append([-vs[a], -s[a - 1, k]])

    def atleast_dp(self, xs, m):
        # dynamic-programming counter r[n][c] = 'at least c of the first n are true' (only the needed band), unit clause r[N][m]
        N = len(xs); prev = {}; cl = self.cl
        for n in range(1, N + 1):
            cur = {}
            for c in range(max(1, m - (N - n)), min(n, m) + 1):
                v = self.new(); cur[c] = v
                a = prev.get(c)
                b = prev.get(c - 1) if c > 1 else 'T'
                base = [-v] + ([a] if a else [])
                cl.append(base + [xs[n - 1]])
                if b != 'T':
                    cl.append(base + ([b] if b else []))
            prev = cur
        cl.append([prev[m]])

    def atleast(self, vs, k):
        if k <= 0:
            return
        self.atmost([-v for v in vs], len(vs) - k)

    def build(self):
        sp, K, R, C, z, cl = self.s, self.K, self.R, self.C, self.z, self.cl
        self.x = {}
        # numbering: all x first (i-major), then all y; unit scripts used k-major, counts are identical
        for i in range(R):
            for k in range(K):
                self.x[k, i] = self.new()
        self.y = {}
        for j in range(C):
            for k in range(K):
                self.y[k, j] = self.new()
        x, y = self.x, self.y
        style = sp.get('style', 'compat')
        if style in ('closed', 'colclosed'):
            for j in range(C):
                ones = [i for i in range(R) if not z(i, j)]
                for k in range(K):
                    for i in ones:
                        cl.append([-y[k, j], -x[k, i]])
                    cl.append([y[k, j]] + [x[k, i] for i in ones])
            for i in range(R if style == 'closed' else 0):
                ones = [j for j in range(C) if not z(i, j)]
                for k in range(K):
                    cl.append([x[k, i]] + [y[k, j] for j in ones])
        else:
            for k in range(K):
                for i in range(R):
                    for j in range(C):
                        if not z(i, j):
                            cl.append([-x[k, i], -y[k, j]])
        skipcells = set()
        for b in sp.get('skip', []):
            rows = b['rows']
            cols = b['cols']
            if cols == 'closure':
                cols = [j for j in range(C) if all(z(i, j) for i in rows)]
            skipcells |= {(i, j) for i in rows for j in cols}
        self.target = [(i, j) for i in range(R) for j in range(C) if z(i, j) and (i, j) not in skipcells]
        if 'target_cells' in sp:
            self.target = [tuple(c) for c in sp['target_cells']]
        if sp.get('cover', True):
            for n_, (i, j) in enumerate(self.target):
                ys = []
                for k in range(K):
                    a = self.new()
                    ys.append(a)
                    cl.append([-a, x[k, i]])
                    cl.append([-a, y[k, j]])
                cl.append(ys)
                if n_ == 0 and sp.get('cover_first_unit'):
                    cl.append([ys[0]])
        if sp.get('nonempty'):
            for k in range(K):
                cl.append([x[k, i] for i in range(R)])
                cl.append([y[k, j] for j in range(C)])
        d = sp.get('deg')
        if d:
            for axis, n, var, cred in (('rows', R, x, 'credit_rows'), ('cols', C, y, 'credit_cols')):
                if axis in d:
                    for p in range(n):
                        t = d[axis] - sum(1 for S in d.get(cred, []) if p in S)
                        self.atleast([var[k, p] for k in range(K)], t)
        for k, rows in sp.get('fix_rows', {}).items():
            for i in range(R):
                cl.append([x[int(k), i]] if i in rows else [-x[int(k), i]])
        for c in sp.get('clauses', []):
            cl.append([self.lit(t) for t in c])
        for a in sp.get('atmost', []):
            self.atmost([self.lit(t) for u in a['lits'] for t in self.expand(u)], a['k'])
        for a in sp.get('atleast', []):
            self.atleast([self.lit(t) for u in a['lits'] for t in self.expand(u)], a['k'])
        inc = sp.get('incidence')
        if inc:   # at least inc['min'] (box, cell) incidences over zero cells of the listed rows (dp counter)
            ps = []
            for k in range(K):
                for i in inc['rows']:
                    for j in range(C):
                        if z(i, j):
                            p = self.new(); ps.append(p); cl.append([-p, x[k, i]]); cl.append([-p, y[k, j]])
            self.atleast_dp(ps, inc['min'])
        un = sp.get('union')
        if un:    # at least un['min'] of the listed cells covered by some box (dp counter)
            us = []
            for (i, j) in un['cells']:
                u = self.new(); us.append(u); ys = []
                for k in range(K):
                    yv = self.new(); ys.append(yv); cl.append([-yv, x[k, i]]); cl.append([-yv, y[k, j]])
                cl.append([-u] + ys)
            self.atleast_dp(us, un['min'])
        ar = sp.get('area')
        if ar:
            es = []
            for (i, j) in self.target:
                e = self.new()
                es.append(e)
                for k in ar.get('excl', []):
                    cl.append([-e, -x[k, i], -y[k, j]])
                ys = []
                for k in ar.get('incl', []):
                    a = self.new()
                    ys.append(a)
                    cl.append([-a, x[k, i]])
                    cl.append([-a, y[k, j]])
                cl.append([-e] + ys)
            self.atleast(es, ar['min'])

    def write(self, out):
        with open(out, 'w') as f:
            f.write('p cnf %d %d\n' % (self.nv, len(self.cl)))
            for c in self.cl:
                f.write(' '.join(map(str, c)) + ' 0\n')
        json.dump({'x': {'%d,%d' % k: v for k, v in self.x.items()}, 'y': {'%d,%d' % k: v for k, v in self.y.items()},
                   'K': self.K, 'M': self.M, 'ncols': self.C,
                   'target_cells': self.s.get('target_cells')}, open(out + '.map', 'w'))


def decode(mapf, modelf):
    mp = json.load(open(mapf))
    val = set()
    for line in open(modelf):
        if line.startswith('v'):
            val |= {int(t) for t in line.split()[1:] if int(t) > 0}
    M, C, K = mp['M'], mp['ncols'], mp['K']
    R = len(M)
    z = lambda i, j: not (M[i] >> j) & 1
    rects = []
    for k in range(K):
        rs = [i for i in range(R) if mp['x']['%d,%d' % (k, i)] in val]
        cs = [j for j in range(C) if mp['y']['%d,%d' % (k, j)] in val]
        rects.append((rs, cs))
        ok0 = all(z(i, j) for i in rs for j in cs)
        cmax = [j for j in range(C) if rs and all(z(i, j) for i in rs)]
        print('rect %d rows %s cols %s area %d allzero %s closed %s' % (k, rs, cs, len(rs) * len(cs), ok0, cmax == cs))
    cov = {(i, j) for rs, cs in rects for i in rs for j in cs}
    unc = [(i, j) for i in range(R) for j in range(C) if z(i, j) and (i, j) not in cov]
    print('uncovered zero cells (incl. skip boxes):', len(unc))
    tc = mp.get('target_cells')
    if tc:
        # target cells: covered by y (chosen columns) and by the closure (every zero column of the chosen rows)
        clo = {(i, j) for rs, cs in rects if rs for i in rs for j in range(C) if all(z(r, j) for r in rs)}
        print('uncovered target cells: %d by chosen columns, %d by closure (of %d)'
              % (sum(1 for i, j in tc if (i, j) not in cov), sum(1 for i, j in tc if (i, j) not in clo), len(tc)))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--spec')
    ap.add_argument('--K', type=int)
    ap.add_argument('--style')
    ap.add_argument('--nonempty', action='store_true')
    ap.add_argument('--skip', action='append', help='rows (comma list); column set = closure; repeatable')
    ap.add_argument('--deg', type=int)
    ap.add_argument('--out', default='rect_cover.cnf')
    ap.add_argument('--decode', nargs=2, metavar=('MAP', 'MODEL'))
    a = ap.parse_args()
    if a.decode:
        return decode(*a.decode)
    sp = json.load(open(a.spec)) if a.spec else {}
    if a.K:
        sp['K'] = a.K
    if a.style:
        sp['style'] = a.style
    if a.nonempty:
        sp['nonempty'] = True
    if a.skip:
        sp['skip'] = [{'rows': [int(t) for t in s.split(',')], 'cols': 'closure'} for s in a.skip]
    if a.deg:
        sp['deg'] = {'rows': a.deg, 'cols': a.deg}
    if 'K' not in sp:
        ap.error('K required')
    e = Enc(sp)
    e.build()
    e.write(a.out)
    print('K', e.K, 'vars', e.nv, 'clauses', len(e.cl), 'target cells', len(e.target))


if __name__ == '__main__':
    main()

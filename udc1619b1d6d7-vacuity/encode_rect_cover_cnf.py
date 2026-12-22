#!/usr/bin/env python3
# tool: CNF for "K all-zero rectangles (row set x_k x column set y_k) cover every zero cell of a 0/1 table (default the AG25 25x30 pattern) except skip-boxes", with optional maximal-rectangle closure, row/column degree quotas (>= d, with credit from fixed boxes), pins/raw clauses, a "free area >= N" count, and a model decoder/checker
# in: --spec spec.json | --K 14 [--skip 0,1,5,6,13,23] [--style closed|compat] [--deg 3] ... --out f.cnf ; --decode f.cnf.map model.txt   out: f.cnf + f.cnf.map (x/y variable numbers), 'K .. vars .. clauses ..'
# by: SATENC 2026-12-22: symbreak (lex / cover, symmetry check), deg_enc direct, deg_direct_extra, --fooling; linux-harvest-C 2026-12-20 (from w6/pef30/enc_d.py, w6/pa836/enc2.py, w5/pd837/enc.py); w6 2026-12-20 decode reports target_cells cover (map stores them)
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
  symbreak     {"mode":"lex","from":F}: row-bitmask lex order on the interchangeable slots F..K-1, appended after all other
               vars (byte-identical to add_rect_lex_order_cnf.py --from=F on the plain CNF);
               {"mode":"cover","from":F,"order":"fool|rare|rowmajor","depth":n|"fool"}: slot t (F <= t < F+n) contains the
               first target cell (order: a maximum fooling set first) not covered by slots < t, lex on the rest.
               The spec is CHECKED to be symmetric in slots F..K-1 (raw clauses, counters, per-slot @aux; ValueError if
               not; "unchecked":true skips). SATENC 12-22: cover mode measured SLOWER than lex (report); use lex.
  deg_enc      "seq" (default, Sinz counter) | "direct" (every K-t+1 slots contain p: C(K,t-1) clauses, no aux)
  deg_direct_extra  true: also append the direct degree clauses (no new vars; RUP w.r.t. the counter)
CLI shortcuts: --K --style --nonempty --skip R[:C] (comma rows; cols = closure) --deg d --out --spec
  --symbreak lex:F | cover:F ; --fooling (print a maximum fooling set of the target = lower bound on K, then exit).
Decode: --decode f.cnf.map model.txt (cadical 'v' lines) prints each rectangle, checks all-zero / maximal / cover.
"""
import sys, json, argparse, itertools

M0 = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
      138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
      272670800, 553914433, 538452098, 539017476, 541132296, 545392688]


def max_fooling_set(cells, comp, limit=2000000):
    """largest set of pairwise incompatible cells (max clique of the incompatibility graph, Tomita-style colouring
    bound on int bitmasks); cells in the given order (rare first); after `limit` nodes the best set found so far"""
    n = len(cells)
    adj = [sum(1 << b for b in range(n) if b != a and not comp(cells[a], cells[b])) for a in range(n)]
    best = []; cnt = [0]
    def colour_sort(P):
        order = []; bounds = []; col = 0; U = P
        while U:
            col += 1; Q = U
            while Q:
                v = (Q & -Q).bit_length() - 1
                Q &= ~adj[v] & ~(1 << v); U &= ~(1 << v)
                order.append(v); bounds.append(col)
        return order, bounds
    def expand(R, P):
        cnt[0] += 1
        if cnt[0] > limit:
            return
        order, bounds = colour_sort(P)
        for idx in range(len(order) - 1, -1, -1):
            if len(R) + bounds[idx] <= len(best):
                return
            v = order[idx]
            NP = P & adj[v]
            if NP:
                expand(R + [v], NP)
            elif len(R) + 1 > len(best):
                best[:] = R + [v]
            P &= ~(1 << v)
    if n:
        expand([], (1 << n) - 1)
    return [cells[v] for v in sorted(best)]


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
                        if sp.get('deg_enc', 'seq') == 'direct':   # every K-t+1 slots contain one through p (no aux)
                            if t > 0:
                                for sub in itertools.combinations(range(K), K - t + 1):
                                    cl.append([var[k, p] for k in sub])
                        else:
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
        sb = sp.get('symbreak')
        if sb:
            self.symbreak(sb)
        if d and sp.get('deg_direct_extra'):
            # redundant copy of the degree quotas as plain clauses (no aux; base numbering unchanged; each clause is
            # RUP w.r.t. the counter: its negation makes the arc-consistent counter conflict by unit propagation)
            for axis, n, var, cred in (('rows', R, x, 'credit_rows'), ('cols', C, y, 'credit_cols')):
                if axis in d:
                    for p in range(n):
                        t = d[axis] - sum(1 for S in d.get(cred, []) if p in S)
                        if t > 0:
                            for sub in itertools.combinations(range(K), K - t + 1):
                                cl.append([var[k, p] for k in sub])

    # ---------------- symmetry breaking on interchangeable slots (SATENC 2026-12-22) ----------------
    def _slot_lits(self, t):
        u = t.lstrip('-')
        if u.startswith('@'):
            return None
        return int(u.split(':')[1])

    def check_free_slots(self, F):
        """raise ValueError unless every spec item is invariant under permutations of slots F..K-1"""
        sp, K = self.s, self.K
        if F >= K - 1:
            return
        for k in sp.get('fix_rows', {}):
            if int(k) >= F:
                raise ValueError('symbreak: fix_rows on free slot %s' % k)
        ar = sp.get('area')
        if ar:
            for key in ('excl', 'incl'):
                S = set(ar.get(key, [])) & set(range(F, K))
                if S and S != set(range(F, K)):
                    raise ValueError('symbreak: area %s splits the free slots' % key)
            bx = ar.get('boxes')
            if isinstance(bx, list):
                S = set(bx) & set(range(F, K))
                if S and S != set(range(F, K)):
                    raise ValueError('symbreak: area boxes splits the free slots')
        items = [('c', 0, tuple(c)) for c in sp.get('clauses', [])]
        items += [('le', a['k'], tuple(t for u in a['lits'] for t in self.expand(u))) for a in sp.get('atmost', [])]
        items += [('ge', a['k'], tuple(t for u in a['lits'] for t in self.expand(u))) for a in sp.get('atleast', [])]
        # aux names bound to one slot (appear only in items whose slot literals all belong to that slot)
        bind = {}
        for _, _, lits in items:
            ks = {self._slot_lits(t) for t in lits} - {None}
            for t in lits:
                u = t.lstrip('-')
                if u.startswith('@'):
                    if ks:
                        bind.setdefault(u, set()).update(ks)
        slot_aux = {}
        for name, ks in bind.items():
            if len(ks) != 1:
                if ks & set(range(F, K)):
                    raise ValueError('symbreak: aux %s ties several slots incl. a free one' % name)
                continue
            slot_aux.setdefault(next(iter(ks)), [])
        order = []
        for _, _, lits in items:
            for t in lits:
                u = t.lstrip('-')
                if u.startswith('@') and u in bind and len(bind[u]) == 1 and u not in order:
                    order.append(u)
        for u in order:
            slot_aux[next(iter(bind[u]))].append(u)
        def canon(perm, amap):
            out = set()
            for kind, k, lits in items:
                nl = []
                for t in lits:
                    neg = t.startswith('-'); u = t[1:] if neg else t
                    if u.startswith('@'):
                        u = amap.get(u, u)
                    else:
                        p = u.split(':')
                        p[1] = str(perm.get(int(p[1]), int(p[1])))
                        u = ':'.join(p)
                    nl.append(('-' if neg else '') + u)
                out.add((kind, k, frozenset(nl)))
            return out
        base = canon({}, {})
        for a in range(F, K - 1):
            b = a + 1
            A, B = slot_aux.get(a, []), slot_aux.get(b, [])
            if len(A) != len(B):
                raise ValueError('symbreak: slots %d and %d have different aux names' % (a, b))
            amap = dict(zip(A, B)); amap.update(zip(B, A))
            if canon({a: b, b: a}, amap) != base:
                raise ValueError('symbreak: spec clauses/counters are not symmetric in slots %d and %d' % (a, b))

    def cell_order(self, how):
        T = list(self.target)
        if how == 'rowmajor':
            return T
        z = self.z
        def comp(c, d):
            return z(c[0], d[1]) and z(d[0], c[1])
        deg = {c: sum(1 for d in T if d != c and comp(c, d)) for c in T}
        rare = sorted(T, key=lambda c: (deg[c], c))
        if how == 'rare':
            return rare
        if how == 'fool':     # maximum fooling set (pairwise incompatible cells; exact B&B, greedy if capped) first, then rare
            F = max_fooling_set(rare, comp)
            S = set(F)
            self.fooling = F
            return F + [c for c in rare if c not in S]
        raise ValueError('symbreak order ' + how)

    def symbreak(self, sb):
        """mode lex: row-bitmask lex order x[F] >=lex x[F+1] >=lex ... (as add_rect_lex_order_cnf.py)
        mode cover: free slot t (t >= F) contains the first target cell (in 'order') that slots 0..t-1 leave uncovered
        (greedy re-ordering of any cover's free slots gives such a model; only aux vars after all others are added)"""
        K, x, y, cl = self.K, self.x, self.y, self.cl
        F = sb.get('from', 0)
        mode = sb.get('mode', 'cover')
        if not sb.get('unchecked'):
            self.check_free_slots(F)
        self.sbinfo = {'mode': mode, 'from': F}
        if mode == 'lex':
            self._lex(F, sb.get('strict'))
            return
        if mode != 'cover':
            raise ValueError('symbreak mode ' + mode)
        self._cover(F, sb)

    def _lex(self, F, strict):
        K, x, cl = self.K, self.x, self.cl
        if True:
            for k in range(F, K - 1):
                prev = None
                for i in range(self.R):
                    a1, b1 = x[k, i], x[k + 1, i]
                    pre = [] if prev is None else [-prev]
                    cl.append(pre + [a1, -b1])
                    e = self.new()
                    cl.append(pre + [-a1, -b1, e])
                    cl.append(pre + [a1, b1, e])
                    prev = e
                if strict:
                    cl.append([-prev])

    def _cover(self, F, sb):
        K, x, y, cl = self.K, self.x, self.y, self.cl
        order = self.cell_order(sb.get('order', 'fool'))
        if sb.get('depth') == 'fool':     # cover-order on as many slots as the greedy fooling set has cells
            self.cell_order('fool')
            depth = len(self.fooling)
        else:
            depth = sb.get('depth', K - F)
        last = min(K, F + depth)          # cover-order on slots F..last-1, lex order on slots last..K-1
        self.sbinfo['last'] = last
        self.sbinfo['order'] = [list(c) for c in order]
        N = len(order)
        u_prev = [None] * N          # u[t][n]: cell order[n] covered by a slot < t (None = false)
        for t in range(last):
            if t >= F:
                P = None             # P = cells order[0..n-1] all covered by slots < t (None = true)
                for n, (i, j) in enumerate(order):
                    u = u_prev[n]
                    pre = ([] if P is None else [-P]) + ([] if u is None else [u])
                    cl.append(pre + [x[t, i]])
                    cl.append(pre + [y[t, j]])
                    if n == N - 1:
                        break
                    if u is None:    # cell never covered by slots < t: every later prefix is false
                        break
                    q = self.new()
                    cl.append([-q, u])
                    if P is not None:
                        cl.append([-q, P])
                    cl.append([q, -u] + ([] if P is None else [-P]))
                    P = q
            if t == last - 1:
                break
            u_cur = []
            for n, (i, j) in enumerate(order):
                v = self.new(); a = u_prev[n]
                cl.append([v, -x[t, i], -y[t, j]])
                if a is None:
                    cl.append([-v, x[t, i]]); cl.append([-v, y[t, j]])
                else:
                    cl.append([v, -a])
                    cl.append([-v, a, x[t, i]]); cl.append([-v, a, y[t, j]])
                u_cur.append(v)
            u_prev = u_cur
        if last < K - 1:
            self._lex(last, sb.get('strict'))

    def write(self, out):
        with open(out, 'w') as f:
            f.write('p cnf %d %d\n' % (self.nv, len(self.cl)))
            for c in self.cl:
                f.write(' '.join(map(str, c)) + ' 0\n')
        json.dump({'x': {'%d,%d' % k: v for k, v in self.x.items()}, 'y': {'%d,%d' % k: v for k, v in self.y.items()},
                   'K': self.K, 'M': self.M, 'ncols': self.C,
                   'target_cells': self.s.get('target_cells'),
                   **({'symbreak': self.sbinfo} if hasattr(self, 'sbinfo') else {})}, open(out + '.map', 'w'))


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
    ap.add_argument('--symbreak', help='lex:F or cover:F (slots F..K-1 interchangeable)')
    ap.add_argument('--fooling', action='store_true', help='print a maximum fooling set of the target cells and exit')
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
    if a.symbreak:
        m, _, f = a.symbreak.partition(':')
        sp['symbreak'] = {'mode': m, 'from': int(f or 0)}
    if 'K' not in sp:
        ap.error('K required')
    e = Enc(sp)
    e.build()
    if a.fooling:
        e.cell_order('fool')
        print('fooling set size', len(e.fooling), 'cells', e.fooling, '(no zero rectangle contains two of them)')
        return
    e.write(a.out)
    print('K', e.K, 'vars', e.nv, 'clauses', len(e.cl), 'target cells', len(e.target))


if __name__ == '__main__':
    main()

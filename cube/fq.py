"""fq.py - CSP model of the eight-coordinate F/Q template (ancestor 76397e124c34), python3 -I.

Statement core: F : Finset (Fin 8) -> Z, Q s = F s + F s^c, F s | 2^|s|, F 0 = 1, F univ = -1,
Q{i} = 0, F{i} in {1,-2}, (F{ij}, Q{ij}) in TABLE, sum_j Q{ij} = 0, Q quadratic (H8),
Q{0,1} <= Q{ij}, Q{0,1} = -18, N = #{pairs: 9 !| Q} = 12, + optional extras.
Subsets = bitmasks 0..255.
"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from csp import CSP

TABLE = [(-1, -33), (-2, -18), (-4, -6), (2, -6), (-2, 0), (1, 0), (4, 0), (-1, 3), (2, 3), (1, 9), (-4, 12), (4, 36)]
QV = sorted(set(q for _, q in TABLE))
FULL = 255


def pc(m):
    return bin(m).count('1')


def divs(k):
    return sorted([2 ** j for j in range(k + 1)] + [-(2 ** j) for j in range(k + 1)])


def build(opts):
    c = CSP()
    F = {m: c.group(('F', m), divs(pc(m))) for m in range(256)}
    pairs = [(i, j) for i in range(8) for j in range(i + 1, 8)]
    Qp = {}
    for (i, j) in pairs:
        Qp[(i, j)] = c.group(('Qp', i, j), QV)
    G = c.groups_info = {}
    c.finish_width_later = True
    # aux groups are created lazily; width fixed at the end -> build constraints in a list first
    cons = []

    def aux(name, dom):
        return c.group(name, dom)

    # partial sums need domains: compute images
    def img(f, *doms):
        return sorted(set(f(t) for t in itertools.product(*doms)))

    D = lambda g: c.doms[g]
    # unary facts
    cons.append(('unary', F[0], 'eq', [1], lambda t: t[0] == 1))
    cons.append(('unary', F[FULL], 'eq', [-1], lambda t: t[0] == -1))
    for i in range(8):
        cons.append(('unary', F[1 << i], 'in', [1, -2], lambda t: t[0] in (1, -2)))
        # Q{i} = 0 : F{i}^c = -F{i}
        cons.append(('fun', [F[1 << i]], F[FULL ^ (1 << i)], 'neg', [], lambda t: -t[0]))
    for extra in opts.get('unit', []):
        m, kind, v = extra
        if kind == 'eq':
            cons.append(('unary', F[m], 'eq', [v], lambda t, v=v: t[0] == v))
        else:
            cons.append(('unary', F[m], 'ne', [v], lambda t, v=v: t[0] != v))
    for (i, j) in pairs:
        m = (1 << i) | (1 << j)
        # table
        cons.append(('pred', [F[m], Qp[(i, j)]], 'table', [], lambda t: (t[0], t[1]) in TABLE))
        # complement: F (m^c) = Qp - F m
        cons.append(('fun', [Qp[(i, j)], F[m]], F[FULL ^ m], 'sub', [], lambda t: t[0] - t[1]))
        mq = opts.get('minQ', -18)
        cons.append(('unary', Qp[(i, j)], 'ge', [mq], lambda t, mq=mq: t[0] >= mq))
    cons.append(('unary', Qp[(0, 1)], 'eq', [opts.get('minQ', -18)], lambda t, mq=opts.get('minQ', -18): t[0] == mq))
    for (a, b, v) in opts.get('Qpin', []):
        cons.append(('unary', Qp[(a, b)], 'eq', [v], lambda t, v=v: t[0] == v))
    c.cons_pending = cons
    # row sums
    rows = []
    for i in (range(8) if opts.get('rows', True) else []):
        js = [j for j in range(8) if j != i]
        prev = Qp[tuple(sorted((i, js[0])))]
        for j in js[1:]:
            q = Qp[tuple(sorted((i, j)))]
            g = aux(('row', i, j), img(lambda t: t[0] + t[1], D(prev), D(q)))
            cons.append(('fun', [prev, q], g, 'add', [], lambda t: t[0] + t[1]))
            prev = g
        cons.append(('unary', prev, 'eq', [0], lambda t: t[0] == 0))
    # N = 12
    if opts.get('N', True):
        prev = None
        for k, p in enumerate(pairs):
            q = Qp[p]
            if prev is None:
                g = aux(('cnt', k), img(lambda t: int(t[0] % 9 != 0), D(q)))
                cons.append(('fun', [q], g, 'nd9', [], lambda t: int(t[0] % 9 != 0)))
            else:
                g = aux(('cnt', k), img(lambda t: t[0] + int(t[1] % 9 != 0), D(prev), D(q)))
                cons.append(('fun', [prev, q], g, 'cnd9', [], lambda t: t[0] + int(t[1] % 9 != 0)))
            prev = g
        cons.append(('unary', prev, 'eq', [12], lambda t: t[0] == 12))
    # Q on 3- and 4-sets: Q s = sum of pairs; F s^c = Q s - F s
    if opts.get('Q34', True):
        def tri(x, y, z, tag):
            g = aux(tag, img(lambda t: t[0] + t[1] + t[2], D(x), D(y), D(z)))
            cons.append(('fun', [x, y, z], g, 'add3', [], lambda t: t[0] + t[1] + t[2]))
            return g
        Q3 = {}
        for m in range(256):
            if pc(m) == 3:
                a, b, d = [i for i in range(8) if m >> i & 1]
                cons.append(('fun', [Qp[(a, b)], Qp[(a, d)], Qp[(b, d)], F[m]], F[FULL ^ m], 'add3sub', [],
                             lambda t: t[0] + t[1] + t[2] - t[3]))
                if opts.get('Q4', True):
                    Q3[m] = tri(Qp[(a, b)], Qp[(a, d)], Qp[(b, d)], ('Q3', m))
        if opts.get('Q4', True):
            for m in range(256):
                if pc(m) == 4:
                    el = [i for i in range(8) if m >> i & 1]
                    d = el[3]
                    u = tri(Qp[(el[0], d)], Qp[(el[1], d)], Qp[(el[2], d)], ('Q4u', m))
                    cons.append(('fun', [Q3[m ^ (1 << d)], u, F[m]], F[FULL ^ m], 'add2sub', [],
                                 lambda t: t[0] + t[1] - t[2]))
    # H13: 3 | (F{ij}-1) + sum_{k not in ij} (F{ijk}-1)
    def modchain(terms, mod, tag):
        """terms: list of (group, coef, const); constraint: sum coef*val + const == 0 mod `mod`"""
        prev = None
        for n, (g, a, b) in enumerate(terms):
            if prev is None:
                h = aux((tag, n), list(range(mod)))
                cons.append(('fun', [g], h, 'lin', [a, b, mod], lambda t, a=a, b=b: (a * t[0] + b) % mod))
            else:
                h = aux((tag, n), list(range(mod)))
                cons.append(('fun', [prev, g], h, 'acc', [a, b, mod], lambda t, a=a, b=b: (t[0] + a * t[1] + b) % mod))
            prev = h
        cons.append(('unary', prev, 'eq', [0], lambda t: t[0] == 0))
    if opts.get('H13', True):
        for (i, j) in pairs:
            m = (1 << i) | (1 << j)
            terms = [(F[m], 1, -1)] + [(F[m | (1 << k)], 1, -1) for k in range(8) if not m >> k & 1]
            modchain(terms, 3, ('h13', i, j))
    if opts.get('H12', True):
        for m in range(256):
            if pc(m) == 4:
                terms = [(F[t], (-1) ** (4 - pc(t)), 0) for t in range(256) if t & m == t]
                modchain(terms, 3, ('h12', m))

    if opts.get('H12x'):
        q, sizes = opts['H12x']
        for (i, j) in pairs:
            rest = [k for k in range(8) if k not in (i, j)]
            I, J = 1 << i, 1 << j
            def Dco(sm, co, w):
                for t, e in ((sm | I | J, 1), (sm | J, -1), (sm | I, -1), (sm, 1)):
                    co[t] = co.get(t, 0) + w * e
            for r in range(2, 7):
                if r not in sizes:
                    continue
                for ks in itertools.combinations(rest, r):
                    sm = sum(1 << k for k in ks)
                    co = {}
                    Dco(sm, co, 1); Dco(0, co, -1)
                    for k in ks:
                        Dco(1 << k, co, -1); Dco(0, co, 1)
                    terms = [(F[t], w % q, 0) for t, w in sorted(co.items()) if w % q]
                    modchain(terms, q, ('h12x', i, j, sm))
    if opts.get('dsum9'):
        for (i, j) in pairs:
            I, J = 1 << i, 1 << j
            co = {}
            def Dco(sm, w):
                for t, e in ((sm | I | J, 1), (sm | J, -1), (sm | I, -1), (sm, 1)):
                    co[t] = co.get(t, 0) + w * e
            for k in range(8):
                if k not in (i, j):
                    Dco(1 << k, 1)
            Dco(0, -4)
            co[I | J] = co.get(I | J, 0) - 1
            co[FULL ^ (I | J)] = co.get(FULL ^ (I | J), 0) - 1
            terms = [(F[t], w % 9, 0) for t, w in sorted(co.items()) if w % 9]
            modchain(terms, 9, ('dsum', i, j))

    if opts.get('graph') is not None:
        E = set(tuple(sorted(e)) for e in opts['graph'])
        for i in range(2, 8):
            for j in range(i + 1, 8):
                want = (i, j) in E
                cons.append(('unary', Qp[(i, j)], 'nd9is', [int(want)], lambda t, w=want: (t[0] % 9 != 0) == w))
    if opts.get('H14', True):
        ab = aux(('ab',), [0, 1])
        case = opts.get('case')   # None: both, 0: a=0, 1: a=1
        if case is not None:
            cons.append(('unary', ab, 'eq', [case], lambda t, c=case: t[0] == c))
        for i in range(2, 8):
            # a = val(ab): nd(Q{a,i});  b = 1-val: not nd(Q{b,i})
            cons.append(('pred', [ab, Qp[(0, i)]], 'h14a0', [], lambda t: (t[1] % 9 != 0) == (t[0] == 0)))
            cons.append(('pred', [ab, Qp[(1, i)]], 'h14a1', [], lambda t: (t[1] % 9 != 0) == (t[0] == 1)))
            js = [j for j in range(2, 8) if j != i]
            prev = None
            for n, j in enumerate(js):
                q = Qp[tuple(sorted((i, j)))]
                h = aux(('h14c', i, n), list(range(n + 2)))
                if prev is None:
                    cons.append(('fun', [q], h, 'nd9', [], lambda t: int(t[0] % 9 != 0)))
                else:
                    cons.append(('fun', [prev, q], h, 'cnd9', [], lambda t: t[0] + int(t[1] % 9 != 0)))
                prev = h
            cons.append(('unary', prev, 'eq', [2], lambda t: t[0] == 2))
    c.finish_width()
    c.onehot()
    for k in cons:
        if k[0] == 'unary':
            c.unary(k[1], k[2], k[3], k[4])
        elif k[0] == 'pred':
            c.pred(k[1], k[2], k[3], k[4])
        else:
            c.fun(k[1], k[2], k[3], k[4], k[5])
    return c


if __name__ == '__main__':
    import sys, json
    opts = json.loads(sys.argv[2]) if len(sys.argv) > 2 else {}
    c = build(opts)
    c.dimacs(sys.argv[1])
    print(len(c.doms), c.W, c.nvars(), len(c.clauses))

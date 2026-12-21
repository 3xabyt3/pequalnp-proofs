"""fit.py - quick SAT model of the 'shape/fit' Fin-8 template (fa28 / 47c9 / ab69 / 5fa2), python3 -I.
SAT-feasibility probe only (old-style constraints; not yet wired to the Lean glue)."""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from csp import CSP

TABLE = [(-2, -18), (-4, -6), (2, -6), (-2, 0), (1, 0), (4, 0), (-1, 3), (2, 3), (1, 9), (-4, 12), (4, 36)]
RV = sorted(set(r for _, r in TABLE))


def pc(m):
    return bin(m).count('1')


def divs(k):
    return sorted([2 ** j for j in range(k + 1)] + [-(2 ** j) for j in range(k + 1)])


def tri_index(a, b, c):
    return a + b * (b - 1) // 2 + c * (c - 1) * (c - 2) // 6


def build(opts):
    c = CSP()
    cons = []
    img = lambda f, *ds: sorted(set(f(t) for t in itertools.product(*ds)))
    D = lambda g: c.doms[g]
    small = [m for m in range(256) if pc(m) <= 4]
    G = {m: c.group(('G', m), divs(pc(m))) for m in small}
    pairs = [(i, j) for i in range(8) for j in range(i + 1, 8)]
    R = {}
    for (i, j) in pairs:
        R[(1 << i) | (1 << j)] = c.group(('R', i, j), RV)
    k = opts['k']
    cons.append(('unary', G[0], 'eq', [1], lambda t: t[0] == 1))
    for i in range(8):
        cons.append(('unary', G[1 << i], 'in', [], lambda t: t[0] in (1, -2)))
    for (m, kind, v) in opts.get('unit', []):
        cons.append(('unary', G[m], kind, [v], (lambda t, v=v: t[0] == v) if kind == 'eq' else (lambda t, v=v: t[0] != v)))
    for (i, j) in pairs:
        m = (1 << i) | (1 << j)
        cons.append(('pred', [G[m], R[m]], 'table', [], lambda t: (t[0], t[1]) in TABLE))
        same = (i // 4 == j // 4)
        cons.append(('unary', R[m], 'nd', [], lambda t, s=same: (t[0] % 9 != 0) == s))
    for a, b, cc in itertools.combinations(range(8), 3):
        m = (1 << a) | (1 << b) | (1 << cc)
        bit = (k >> tri_index(a, b, cc)) & 1
        cons.append(('unary', G[m], 'tb', [], lambda t, bit=bit: (t[0] % 3 == 2) == bool(bit)))
    # row sums
    for i in range(8):
        js = [j for j in range(8) if j != i]
        prev = R[(1 << i) | (1 << js[0])]
        for j in js[1:]:
            q = R[(1 << i) | (1 << j)]
            g = c.group(('row', i, j), img(lambda t: t[0] + t[1], D(prev), D(q)))
            cons.append(('fun', [prev, q], g, 'add', [], lambda t: t[0] + t[1]))
            prev = g
        cons.append(('unary', prev, 'eq', [0], lambda t: t[0] == 0))
    # R s for |s| = 3, 4 and (R s - G s) | 2^(8-|s|)
    Rs = dict(R)
    for m in small:
        if pc(m) == 3:
            a, b, d = [i for i in range(8) if m >> i & 1]
            ps = [R[(1 << a) | (1 << b)], R[(1 << a) | (1 << d)], R[(1 << b) | (1 << d)]]
            g = c.group(('R3', m), img(lambda t: sum(t), *[D(p) for p in ps]))
            cons.append(('fun', ps, g, 'add3', [], lambda t: sum(t)))
            Rs[m] = g
    for m in small:
        if pc(m) == 4:
            el = [i for i in range(8) if m >> i & 1]
            d = el[3]
            ps = [R[(1 << e) | (1 << d)] for e in el[:3]]
            u = c.group(('U4', m), img(lambda t: sum(t), *[D(p) for p in ps]))
            cons.append(('fun', ps, u, 'add3', [], lambda t: sum(t)))
            g = c.group(('R4', m), img(lambda t: t[0] + t[1], D(Rs[m ^ (1 << d)]), D(u)))
            cons.append(('fun', [Rs[m ^ (1 << d)], u], g, 'add', [], lambda t: t[0] + t[1]))
            Rs[m] = g
    for m in small:
        if m == 0:
            continue
        if pc(m) == 1:
            # R {i} = 0 : (0 - G) | 2^7
            cons.append(('unary', G[m], 'r1', [], lambda t: abs(t[0]) in [2 ** j for j in range(8)]))
            continue
        lim = set(divs(8 - pc(m)))
        cons.append(('pred', [Rs[m], G[m]], 'rgdiv', [], lambda t, L=lim: (t[0] - t[1]) in L))

    def modchain(terms, mod, tag):
        prev = None
        for n, (g, a, b) in enumerate(terms):
            h = c.group((tag, n), list(range(mod)))
            if prev is None:
                cons.append(('fun', [g], h, 'lin', [], lambda t, a=a, b=b: (a * t[0] + b) % mod))
            else:
                cons.append(('fun', [prev, g], h, 'acc', [], lambda t, a=a, b=b: (t[0] + a * t[1] + b) % mod))
            prev = h
        cons.append(('unary', prev, 'eq', [0], lambda t: t[0] == 0))
    # 9 | alternating sums on 4-sets
    for m in small:
        if pc(m) == 4:
            terms = [(G[t], (-1) ** pc(t) % 9, 0) for t in range(256) if t & m == t]
            modchain(terms, 9, ('alt', m))
    # 9 | sum_k d i j {k} - 4 d i j 0 - R{ij}
    for (i, j) in pairs:
        I, J = 1 << i, 1 << j
        co = {}
        def Dco(sm, w):
            for t, e in ((sm | I | J, 1), (sm | I, -1), (sm | J, -1), (sm, 1)):
                co[t] = co.get(t, 0) + w * e
        for kk in range(8):
            if kk not in (i, j):
                Dco(1 << kk, 1)
        Dco(0, -4)
        terms = [(G[t], w % 9, 0) for t, w in sorted(co.items()) if w % 9] + [(R[I | J], 8, 0)]
        modchain(terms, 9, ('dsum', i, j))
    if opts.get('J'):
        H = [s for s in small if pc(s) < 4 or (pc(s) == 4 and s & 1)]
        Jg = {}
        for s in H:
            gs, rs = G[s], (Rs[s] if s in Rs else None)
            n = pc(s)
            def Jf(g, r, n=n):
                z = 1 if g % 3 == 1 else -1
                return (4 * (8 - 2 * n) * (4 * z - 2 * g + r) + 14 * (r // 3) * (2 * z * g - 3 - z * r)) % 9
            if rs is None:
                h = c.group(('J', s), img(lambda t: Jf(t[0], 0), D(gs)))
                cons.append(('fun', [gs], h, 'J', [], lambda t, Jf=Jf: Jf(t[0], 0)))
            else:
                h = c.group(('J', s), img(lambda t: Jf(t[0], t[1]), D(gs), D(rs)))
                cons.append(('fun', [gs, rs], h, 'J', [], lambda t, Jf=Jf: Jf(t[0], t[1])))
            Jg[s] = h
        for (i, j) in pairs:
            terms = []
            for s in H:
                sg = (-1 if s >> i & 1 else 1) * (-1 if s >> j & 1 else 1)
                terms.append((Jg[s], sg % 9, 0))
            modchain(terms, 9, ('jsum', i, j))
    c.finish_width()
    c.onehot()
    for kx in cons:
        if kx[0] == 'unary':
            c.unary(kx[1], kx[2], kx[3], kx[4])
        elif kx[0] == 'pred':
            c.pred(kx[1], kx[2], kx[3], kx[4])
        else:
            c.fun(kx[1], kx[2], kx[3], kx[4], kx[5])
    return c


if __name__ == '__main__':
    import json
    opts = json.loads(sys.argv[2])
    c = build(opts)
    c.dimacs(sys.argv[1])
    print(len(c.doms), c.W, c.nvars(), len(c.clauses))

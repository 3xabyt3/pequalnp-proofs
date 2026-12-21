"""csp2.py - CSP over linear forms of an unknown x : Nat -> Int, mirrored by tools/cube/CubeLib.lean.

Group g: desc = (terms [(coef, xidx)], const, q) -> value evalD = (sum coef*x[xidx] + const) [% q];
domain dom[g] (list of ints); defk[g] = index of the constraint that proves the domain.
Constraint k (k >= 1; tag 0 = one-hot clauses): (kind, fact, pcode, scope, params)
  kind 0: definitional linrel (pcode 3): out = (sum a_i in_i + b) [% q]; out's desc is the combination
  kind 1: fact-backed: the scope's descs must equal facts(fact).lins (checked in Lean), Lean glue proves the fact.
pcodes as CubeLib.evalP: 1 member, 2 non-member, 3 linrel [b, q, a...], 4 table [x1,y1,...],
  5 count [q, n], 6 case [c].
"""
import itertools


def zzenc(v):          # Int -> zigzag Nat (CubeLib.zz inverse)
    return 2 * v if v >= 0 else -2 * v - 1


def linsum(a, t):
    return sum(x * y for x, y in zip(a, t))


def evalP(pc, ps, t):
    if pc == 1:
        return t[0] in ps
    if pc == 2:
        return t[0] not in ps
    if pc == 3:
        y = linsum(ps[2:], t) + ps[0]
        q = ps[1]
        return t[-1] == (y if q == 0 else y % q)
    if pc == 4:
        return any(ps[i] == t[0] and ps[i + 1] == t[1] for i in range(0, len(ps) - 1, 2))
    if pc == 5:
        return sum(1 for u in t if u % ps[0] != 0) == ps[1]
    if pc == 6:
        return (t[1] % 9 != 0) == (t[0] == ps[0])
    return False


def norm(terms):
    d = {}
    for c, m in terms:
        d[m] = d.get(m, 0) + c
    return tuple(sorted((m, c) for m, c in d.items() if c))


class CSP2:
    def __init__(self):
        self.dom, self.terms, self.const, self.q, self.defk, self.names = [], [], [], [], [], []
        self.cons = [None]          # constraint 0 = one-hot (tag 0)
        self.factmeta = []          # (fact index, lins) per fact-backed constraint (for the Lean-side cross check)

    # ---- groups ----
    def _group(self, name, terms, const, q, dom):
        dom = sorted(set(dom))
        self.dom.append(dom); self.terms.append(list(terms)); self.const.append(const); self.q.append(q)
        self.defk.append(0); self.names.append(name)
        return len(self.dom) - 1

    def lin(self, g):
        return (self.terms[g], self.const[g], self.q[g])

    def base(self, name, terms, const, dom, fact):
        """group = linear form, domain proven by a member fact (index `fact`)"""
        g = self._group(name, terms, const, 0, dom)
        self.defk[g] = self.add_fact([g], 1, list(self.dom[g]), fact, clauses=False)
        return g

    def aux(self, name, ins, coefs, b=0, q=0, dom=None, domfact=None):
        """out = (sum coefs*ins + b) [% q], definitional; with `domfact` the domain `dom` is proven by a
        member fact (index domfact) instead of the image check"""
        ts, c = [], b
        for a, g in zip(coefs, ins):
            ts += [(a * cc, m) for cc, m in self.terms[g]]
            c += a * self.const[g]
            assert self.q[g] in (0, q)
        if dom is not None:
            pass
        elif q:
            dom = list(range(q))
        else:
            dom = sorted(set(linsum(coefs, t) + b for t in itertools.product(*[self.dom[g] for g in ins])))
        out = self._group(name, ts, c, q, dom)
        k = len(self.cons)
        self.cons.append((0, 0, 3, list(ins) + [out], [b, q] + list(coefs)))
        self.defk[out] = k
        if domfact is not None:
            self.defk[out] = self.add_fact([out], 1, list(self.dom[out]), domfact)
        return out

    def add_fact(self, scope, pcode, params, fact, clauses=True):
        k = len(self.cons)
        self.cons.append((1, fact, pcode, list(scope), list(params)))
        return k

    # ---- CNF ----
    def var(self, g, v):
        return self.vbase[g] + self.dom[g].index(v)

    def cnf(self):
        self.vbase, n = [], 1
        for d in self.dom:
            self.vbase.append(n); n += len(d)
        self.nv = n - 1
        cl = []
        for g, d in enumerate(self.dom):
            cl.append(([self.var(g, v) for v in d], [], 0))
            for a, b in itertools.combinations(d, 2):
                cl.append(([], [self.var(g, a), self.var(g, b)], 0))
        for k in range(1, len(self.cons)):
            kind, fact, pc, sc, ps = self.cons[k]
            if pc == 1 and len(sc) == 1:
                g = sc[0]
                ok = [v for v in self.dom[g] if v in ps]
                if len(ok) < len(self.dom[g]):
                    cl.append(([self.var(g, v) for v in ok], [], k))
            elif pc == 2 and len(sc) == 1:
                g = sc[0]
                for v in self.dom[g]:
                    if v in ps:
                        cl.append(([], [self.var(g, v)], k))
            elif pc == 3:
                ins, out = sc[:-1], sc[-1]
                b, q, co = ps[0], ps[1], ps[2:]
                for t in itertools.product(*[self.dom[g] for g in ins]):
                    y = linsum(co, t) + b
                    y = y % q if q else y
                    pos = [self.var(out, y)] if y in self.dom[out] else []
                    if pos and len(self.dom[out]) == 1:
                        continue
                    cl.append((pos, [self.var(g, v) for g, v in zip(ins, t)], k))
            else:
                for t in itertools.product(*[self.dom[g] for g in sc]):
                    if not evalP(pc, ps, list(t)):
                        cl.append(([], [self.var(g, v) for g, v in zip(sc, t)], k))
        self.clauses = cl
        return cl

    def dimacs(self, path):
        with open(path, 'w') as f:
            f.write(f'p cnf {self.nv} {len(self.clauses)}\n')
            for p, n, _ in self.clauses:
                f.write(' '.join(map(str, p + [-x for x in n])) + ' 0\n')

    def atom(self, v):
        """var -> (group, value)"""
        import bisect
        g = bisect.bisect_right(self.vbase, v) - 1
        return g, self.dom[g][v - self.vbase[g]]

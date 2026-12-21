"""csp.py - tiny finite-domain CSP -> CNF with per-clause justification tags (python3 -I).

Groups g = 0..NG-1, each with a domain (list of ints, distinct). Atom variable for (g, idx) is
    v = 1 + g*W + idx                           (W = width, fixed per instance)
meaning "val g = dom[g][idx]". Clauses carry a tag = index of the constraint that justifies them
(tag 0 = the trivial constraint: one-hot ALO / AMO of one group).

Constraint kinds (mirrored in tools/cube/CubeLib.lean):
  ('pred', scope, name, args)  : P(vals of scope) holds; clauses are checked by enumerating the
                                 region of tuples that falsify the clause (must all fail P)
  ('fun', inputs, out, name, args): val out = f(vals of inputs) (clauses: -inputs + out=f(..))
Predicate / function names are interpreted by evalP / evalF below and by the Lean side.
"""
import itertools


class CSP:
    def __init__(self):
        self.doms = []        # list of value lists
        self.names = []
        self.cons = [('triv', [], 'triv', [])]   # tag 0
        self.clauses = []     # (pos list, neg list, tag)

    def group(self, name, dom):
        dom = sorted(set(dom))
        self.doms.append(dom)
        self.names.append(name)
        return len(self.doms) - 1

    def finish_width(self):
        self.W = max(len(d) for d in self.doms)

    def var(self, g, val):
        return 1 + g * self.W + self.doms[g].index(val)

    # ---- constraint emission ----
    def onehot(self):
        for g, d in enumerate(self.doms):
            self.clauses.append(([self.var(g, c) for c in d], [], 0))
            for a, b in itertools.combinations(d, 2):
                self.clauses.append(([], [self.var(g, a), self.var(g, b)], 0))

    def pred(self, scope, name, args, P):
        """direct encoding: one nogood per falsifying tuple (only for small scopes)"""
        k = len(self.cons)
        self.cons.append(('pred', list(scope), name, list(args)))
        for t in itertools.product(*[self.doms[g] for g in scope]):
            if not P(t):
                self.clauses.append(([], [self.var(g, c) for g, c in zip(scope, t)], k))
        return k

    def unary(self, g, name, args, P):
        """unary predicate as a single clause listing the allowed values"""
        k = len(self.cons)
        self.cons.append(('pred', [g], name, list(args)))
        ok = [c for c in self.doms[g] if P((c,))]
        self.clauses.append(([self.var(g, c) for c in ok], [], k))
        return k

    def fun(self, inputs, out, name, args, f):
        k = len(self.cons)
        self.cons.append(('fun', list(inputs), out, name, list(args)))
        for t in itertools.product(*[self.doms[g] for g in inputs]):
            y = f(t)
            pos = [self.var(out, y)] if y in self.doms[out] else []
            self.clauses.append((pos, [self.var(g, c) for g, c in zip(inputs, t)], k))
        return k

    def nvars(self):
        return len(self.doms) * self.W

    def dimacs(self, path):
        with open(path, 'w') as f:
            f.write(f'p cnf {self.nvars()} {len(self.clauses)}\n')
            for p, n, _ in self.clauses:
                f.write(' '.join(map(str, p + [-x for x in n])) + ' 0\n')

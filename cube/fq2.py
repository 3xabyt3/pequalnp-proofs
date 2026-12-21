"""fq2.py - FQ template (ancestor 76397e124c34, 'Q := F s + F s^c' pieces) as a CSP2 instance whose
fact indices match tools/cube/FQGlue.lean (python3 -I).  x m = F (ofMask m) (m < 256), x 256 = a (H14 case).
"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from csp2 import CSP2

TABLE = [(-1, -33), (-2, -18), (-4, -6), (2, -6), (-2, 0), (1, 0), (4, 0), (-1, 3), (2, 3), (1, 9), (-4, 12), (4, 36)]
QV = [-33, -18, -6, 0, 3, 9, 12, 36]
QMIN = [-18, -6, 0, 3, 9, 12, 36]
FULL = 255
# fact index layout (FQGlue.lean: fqFact)
B_DOM, B_QPD, B_TAB, B_CMP, B_SNG, B_E0, B_EU, B_MIN, B_Q01 = 0, 256, 320, 384, 392, 400, 401, 402, 466
B_Q3, B_Q4, B_H13, B_H12, B_AB, B_C0, B_C1, B_CNT, B_S3, B_U, B_UNIT = 467, 979, 5075, 5139, 9235, 9236, 9244, 9252, 9260, 9772, 13868
IMG3 = sorted(set(a + b + c for a in QV for b in QV for c in QV))


def pc(m):
    return bin(m).count('1')


def divs(k):
    return sorted([2 ** j for j in range(k + 1)] + [-(2 ** j) for j in range(k + 1)])


def bits(m):
    return [i for i in range(8) if m >> i & 1]


def build(opts):
    """opts: unit = [(mask, 'eq'|'ne', v)] unit facts (B_UNIT + n), case = None | 0 | 1 (a = 0/1 known) ,
    parts: which hypothesis families to use"""
    c = CSP2()
    parts = set(opts.get('parts', ['core', 'Q3', 'Q4', 'H12', 'H13', 'H14', 'CNT']))
    F = {m: c.base(('F', m), [(1, m)], 0, divs(pc(m)), B_DOM + m) for m in range(256)}
    P = [(a, b) for a in range(8) for b in range(a + 1, 8)]
    Qp = {}
    for a, b in P:
        p = (1 << a) | (1 << b)
        Qp[(a, b)] = c.base(('Q', a, b), [(1, p), (1, FULL - p)], 0, QV, B_QPD + a * 8 + b)
    qp = lambda a, b: Qp[(min(a, b), max(a, b))]
    flat = [v for t in TABLE for v in t]
    for a, b in P:
        p = (1 << a) | (1 << b)
        c.add_fact([F[p], Qp[(a, b)]], 4, flat, B_TAB + a * 8 + b)
        c.add_fact([Qp[(a, b)]], 1, QMIN, B_MIN + a * 8 + b)
    c.add_fact([Qp[(0, 1)]], 1, [-18], B_Q01)
    c.add_fact([F[0]], 1, [1], B_E0)
    c.add_fact([F[FULL]], 1, [-1], B_EU)
    for i in range(8):
        c.add_fact([F[1 << i]], 1, [-2, 1], B_SNG + i)
        c.add_fact([F[1 << i], F[FULL ^ (1 << i)]], 3, [0, 0, -1], B_CMP + i)
    c.dummy_fact = B_QPD
    c.unit_facts = []      # (lean fact term, hypothesis kind) in B_UNIT order
    for (m, kind, v) in opts.get('unit', []):
        c.add_fact([F[m]], 1 if kind == 'eq' else 2, [v], B_UNIT + len(c.unit_facts))
        c.unit_facts.append((f'([fF {m}], {1 if kind == "eq" else 2}, [{v}])', ('F', m, kind, v)))
    for (a, b, nd) in opts.get('pins', []):
        c.add_fact([Qp[(a, b)]], 5, [9, int(nd)], B_UNIT + len(c.unit_facts))
        c.unit_facts.append((f'([(fQ {a} {b}, 0)], 5, [9, {int(nd)}])', ('Q9', a, b, nd)))
    if 'Q3' in parts:
        for a, b, d in itertools.combinations(range(8), 3):
            m = (1 << a) | (1 << b) | (1 << d)
            c.add_fact([qp(a, b), qp(a, d), qp(b, d), F[m], F[FULL ^ m]], 3, [0, 0, 1, 1, 1, -1],
                       B_Q3 + a * 64 + b * 8 + d)
    if 'Q4' in parts:
        S3 = {}
        for a, b, cc, d in itertools.combinations(range(8), 4):
            m = (1 << a) | (1 << b) | (1 << cc) | (1 << d)
            if (a, b, cc) not in S3:
                S3[(a, b, cc)] = c.aux(('S3', a, b, cc), [qp(a, b), qp(a, cc), qp(b, cc)], [1, 1, 1], dom=IMG3,
                                       domfact=B_S3 + a * 64 + b * 8 + cc)
            u = c.aux(('U', m), [qp(a, d), qp(b, d), qp(cc, d)], [1, 1, 1], dom=IMG3,
                      domfact=B_U + a * 512 + b * 64 + cc * 8 + d)
            c.add_fact([S3[(a, b, cc)], u, F[m], F[FULL ^ m]], 3, [0, 0, 1, 1, -1],
                       B_Q4 + a * 512 + b * 64 + cc * 8 + d)

    def chain(terms, q, tag, fact):
        """terms [(group, coef, const)]; aux h_n = (h_{n-1} + coef*g + const) % q; fact: h_last in [0]"""
        prev = None
        for n, (g, a, b) in enumerate(terms):
            if prev is None:
                prev = c.aux((tag, n), [g], [a], b, q)
            else:
                prev = c.aux((tag, n), [prev, g], [1, a], b, q)
        c.add_fact([prev], 1, [0], fact)
    if 'H13' in parts:
        for i, j in P:
            m = (1 << i) | (1 << j)
            terms = [(F[m], 1, -1)] + [(F[m | (1 << k)], 1, -1) for k in range(8) if k not in (i, j)]
            chain(terms, 3, ('h13', i, j), B_H13 + i * 8 + j)
    if 'H12' in parts:
        for a, b, cc, d in itertools.combinations(range(8), 4):
            m = (1 << a) | (1 << b) | (1 << cc) | (1 << d)
            terms = [(F[t], (-1) ** (4 - pc(t)), 0) for t in range(256) if t & m == t]
            chain(terms, 3, ('h12', m), B_H12 + a * 512 + b * 64 + cc * 8 + d)
    if 'H14' in parts:
        ab = c.base(('ab',), [(1, 256)], 0, [0, 1], B_AB)
        for i in range(2, 8):
            c.add_fact([ab, qp(0, i)], 6, [0], B_C0 + i)
            c.add_fact([ab, qp(1, i)], 6, [1], B_C1 + i)
            if 'CNT' in parts:
                c.add_fact([qp(i, j) for j in range(2, 8) if j != i], 5, [9, 2], B_CNT + i)
        if opts.get('case') is not None:
            c.add_fact([ab], 1, [opts['case']], B_UNIT + len(c.unit_facts))
            c.unit_facts.append((f'([fab], 1, [{opts["case"]}])', ('case', opts['case'])))
    return c


if __name__ == '__main__':
    import json
    opts = json.loads(sys.argv[2]) if len(sys.argv) > 2 else {}
    c = build(opts)
    c.cnf()
    c.dimacs(sys.argv[1])
    print(len(c.dom), len(c.cons), c.nv, len(c.clauses))

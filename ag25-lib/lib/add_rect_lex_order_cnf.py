#!/usr/bin/env python3
# tool: append rectangle-symmetry breaking to an encode_rect_cover_cnf CNF: row-bitmask lex order x[0] >=lex x[1] >=lex ... >=lex x[K-1] (row 0 most significant), aux 'prefix equal' vars; sound for any CNF whose K rectangles are interchangeable
# in: IN.cnf IN.cnf.map OUT.cnf [--strict] [--from N] (order only rectangles N..K-1, e.g. after pinned ones)   out: OUT.cnf ('p cnf' header updated), prints 'K .. added vars .. clauses ..'
# by: w2 2026-12-21 (611978dced29, mask 2098210 'no 12 rectangles cover E' SAT probe)
"""python3 -I; stdlib only.
Clauses per adjacent pair (k, k+1), e_{-1} = true, e_i = rows 0..i equal:
  e_{i-1} -> x[k,i] or not x[k+1,i]                (no first difference with x[k] < x[k+1])
  e_{i-1} and x[k,i] = x[k+1,i] -> e_i             (prefix equality propagates)
--strict additionally forbids x[k] = x[k+1] (e_{R-1} false): only sound when duplicate rectangles can be dropped
(cover CNFs with 'at most K' semantics but NOT with --nonempty: keep the default there).
Any lex-descending sorting of a model satisfies the added clauses, so SAT/UNSAT is unchanged."""
import sys, json


def main():
    a = [x for x in sys.argv[1:] if not x.startswith('--')]
    strict = '--strict' in sys.argv
    first = 0
    for x in sys.argv[1:]:
        if x.startswith('--from='):
            first = int(x.split('=')[1])
    cnf, mp, out = a
    m = json.load(open(mp))['x']
    K = 1 + max(int(k.split(',')[0]) for k in m)
    R = 1 + max(int(k.split(',')[1]) for k in m)
    x = lambda k, i: m['%d,%d' % (k, i)]
    lines = open(cnf).read().split('\n')
    hdr = [l for l in lines if l.startswith('p cnf')][0].split()
    nv, nc = int(hdr[2]), int(hdr[3])
    body = [l for l in lines if l and not l.startswith('p ') and not l.startswith('c ')]
    add = []
    for k in range(first, K - 1):
        prev = None
        for i in range(R):
            a1, b1 = x(k, i), x(k + 1, i)
            pre = [] if prev is None else [-prev]
            add.append(pre + [a1, -b1])
            nv += 1; e = nv
            add.append(pre + [-a1, -b1, e])
            add.append(pre + [a1, b1, e])
            prev = e
        if strict:
            add.append([-prev])
    with open(out, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, nc + len(add)))
        f.write('\n'.join(body) + '\n')
        for c in add:
            f.write(' '.join(map(str, c)) + ' 0\n')
    print('K', K, 'added vars', nv - int(hdr[2]), 'clauses', len(add))


if __name__ == '__main__':
    main()

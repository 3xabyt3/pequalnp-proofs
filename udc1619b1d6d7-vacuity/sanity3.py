# sanity model check for enc3 CNFs: fix H and the 9 K row sets as unit clauses, write CNF for cadical
import sys, json
cnf, mapf, out = sys.argv[1], sys.argv[2], sys.argv[3]
H = [2, 21, 22]
S = [[1, 2, 9, 14, 16, 17], [2, 4, 15, 18, 23, 24], [7, 8, 17, 19, 21, 23], [3, 13, 15, 16, 20, 21], [0, 4, 7, 9, 11, 12], [4, 5, 8, 10, 13, 19], [0, 3, 10, 11, 17, 18], [6, 7, 10, 16, 20, 24], [3, 8, 12, 14, 22, 24]]
key = lambda R: tuple(1 if i in R else 0 for i in range(25))
S.sort(key=key, reverse=True)
g1, g2 = sorted(S[:5], key=key, reverse=True), sorted(S[5:], key=key, reverse=True)
slots = [H] + g1 + g2
m = json.load(open(mapf))
units = []
for k, R in enumerate(slots):
    for i in range(25):
        v = m['x']['%d,%d' % (k, i)]
        units.append(v if i in R else -v)
lines = open(cnf).read().split('\n')
hdr = [l for l in lines if l.startswith('p cnf')][0].split()
nv, nc = int(hdr[2]), int(hdr[3])
body = [l for l in lines if l and not l.startswith('p ') and not l.startswith('c')]
with open(out, 'w') as f:
    f.write('p cnf %d %d\n' % (nv, nc + len(units)))
    f.write('\n'.join(body) + '\n')
    for u in units:
        f.write('%d 0\n' % u)
print('units', len(units))

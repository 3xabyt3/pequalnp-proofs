# pick the H cubes (slot 0 rows) listed in a file from an enum_closed_branch_cubes .icnf (map gives x[0,i] vars)
import sys, json
icnf, mapf, hfile, out = sys.argv[1:5]
m = json.load(open(mapf)); x0 = {m['x']['0,%d' % i]: i for i in range(25)}
want = {tuple(sorted(int(t) for t in l.split(','))) for l in open(hfile) if l.strip()}
lines = open(icnf).read().split('\n'); keep = []
for l in lines:
    if not l.startswith('a '): continue
    lits = [int(t) for t in l.split()[1:-1]]
    H = tuple(sorted(x0[v] for v in lits if v > 0 and v in x0))
    if H in want: keep.append(l)
open(out, 'w').write('p inccnf\n' + '\n'.join(keep) + '\n')
print('picked', len(keep), 'of', len(want))

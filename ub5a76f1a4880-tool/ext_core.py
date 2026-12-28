# given a decoded core model (T, d0 over F_p), test whether w_j (j in 1,3,4) zero-free solving all sigma(1)=j sgn eqs exists
import sys, json, itertools
M = json.loads(open(sys.argv[1]).readline()); p = M['p']; T = M['T']
def sgn(q):
    s = 1
    for a in range(len(q)):
        for b in range(a+1, len(q)):
            if q[a] > q[b]: s = -s
    return s
for j in (1, 3, 4):
    rows = []
    for s in itertools.permutations(range(5)):
        if s[1] != j: continue
        rows.append(([T[t][0][s[2]]*T[t][1][s[3]]*T[t][2][s[4]] % p for t in range(4)], sgn(s) % p))
    sols = [w for w in itertools.product(range(1, p), repeat=4) if all(sum(a*b for a, b in zip(r, w)) % p == c for r, c in rows)]
    allsols = [w for w in itertools.product(range(p), repeat=4) if all(sum(a*b for a, b in zip(r, w)) % p == c for r, c in rows)]
    print('j', j, 'zero-free solutions', len(sols), 'any solutions', len(allsols))

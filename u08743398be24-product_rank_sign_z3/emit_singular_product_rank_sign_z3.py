# tool: emit a Singular script testing whether sgn on S_5 is a sum of 3+K product functions in the Z3 class
#       (pi = (1 2 3) on rows+cols: one orbit X, P X P^T, P^2 X P^-2 with common scalar c, plus K pi-invariant matrices B_k with scalar d_k).
#       Normal forms: X row 0 = column 0 = 1; B_k orbit values at (0,4),(4,0),(4,4),(0,1),(1,0) = 1 (valid when those entries are nonzero);
#       u c = 1, w_k d_k = 1. One equation per pi-conjugacy orbit of S_5 (44). Gröbner basis {1} => no rep of that normal form.
# in: K [--zero00] [--zeros 'r,c;..'] [--ones 'r,c;..' (5 gauge-independent cells of B_k set to 1; default (0,4),(4,0),(4,4),(0,1),(1,0))] [--char P]   out: Singular script on stdout (run: Singular -q script.sing)
# by: w2 2026-12-27 (units df7a97d75f32 / 08743398be24)
import sys, itertools
K = int(sys.argv[1]); zero00 = '--zero00' in sys.argv
char = int(sys.argv[sys.argv.index('--char') + 1]) if '--char' in sys.argv else 0
def cells(flag, d):
    if flag not in sys.argv: return d
    return {tuple(map(int, c.split(','))) for c in sys.argv[sys.argv.index(flag) + 1].split(';')}
ONE_ARG = cells('--ones', None); ZEROS = cells('--zeros', set())
pi = [0, 2, 3, 1, 4]
def sgn(p):
    s = 1; p = list(p)
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s
orb = {}
for a in range(5):
    for b in range(5):
        o = min([(a, b), (pi[a], pi[b]), (pi[pi[a]], pi[pi[b]])]); orb[(a, b)] = o
reps = sorted(set(orb.values())); ONE = ONE_ARG if ONE_ARG else {(0, 4), (4, 0), (4, 4), (0, 1), (1, 0)}
ONE = {orb[c] for c in ONE}; ZEROS = {orb[c] for c in ZEROS}
V = ['c', 'u'] + ['x%d%d' % (i, j) for i in range(1, 5) for j in range(1, 5)]
for k in range(K):
    V += ['d%d' % k, 'w%d' % k] + ['y%d_%d%d' % (k, a, b) for (a, b) in reps if (a, b) not in ONE and not (k == 0 and zero00 and (a, b) == (0, 0)) and not (k == 0 and (a, b) in ZEROS)]
def X(i, j): return '1' if i == 0 or j == 0 else 'x%d%d' % (i, j)
inv = [pi.index(i) for i in range(5)]
def Xk(t, i, j):  # entry (i,j) of P^t X P^-t = X[pi^-t i, pi^-t j]
    for _ in range(t): i, j = inv[i], inv[j]
    return X(i, j)
def Y(k, a, b):
    o = orb[(a, b)]
    if o in ONE: return '1'
    if k == 0 and zero00 and o == (0, 0): return '0'
    if k == 0 and o in ZEROS: return '0'
    return 'y%d_%d%d' % (k, o[0], o[1])
seen = set(); eqs = []
for p in itertools.permutations(range(5)):
    cls = min(tuple(q) for q in [p, tuple(pi[p[inv[i]]] for i in range(5)), tuple(pi[pi[p[inv[inv[i]]]]] for i in range(5))])
    if cls in seen: continue
    seen.add(cls)
    terms = []
    for t in range(3): terms.append('c*' + '*'.join(Xk(t, j, p[j]) for j in range(5)))
    for k in range(K):
        f = [Y(k, j, p[j]) for j in range(5)]
        if '0' not in f: terms.append('d%d*' % k + '*'.join(f))
    eqs.append('(' + '+'.join(terms) + ')-(' + str(sgn(p)) + ')')
eqs.append('u*c-1'); eqs += ['w%d*d%d-1' % (k, k) for k in range(K)]
print('ring R = %d,(%s),dp;' % (char, ','.join(V)))
print('ideal I = ' + ',\n'.join(eqs) + ';')
print('option(redSB); ideal G = std(I); print(size(G)); if (size(G) < 6) { print(G); } print(dim(G)); quit;')
print('// equations: %d orbit classes' % len(seen), file=sys.stderr)

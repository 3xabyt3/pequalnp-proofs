# tool: least-squares fit of sgn on S_5 by product functions f_k(s) = prod_j A_k[j, s(j)] over C inside a Z3-SYMMETRIC class:
#       pi = (1 2 3) acts on rows and columns together; terms = one pi-orbit A, P A P^T, P^2 A P^-2 plus K pi-invariant matrices.
#       Optional forced zero at cell (0,0) of the first invariant matrix (stratum of df7a97d75f32). Both random-LM floors of the
#       unconstrained problem (r=4: 3.9889, r=5: 0.9369) are attained in this class, at a fraction of the variables.
# in: --inv K (invariant matrices, default 1) --zero00 --zeros 'r,c;r,c' (more zeros in that matrix) --starts N --seed S --maxnfev M
# out: one line per start (residual 2-norm, best so far) and a final 'best' line; 0 => a numerical (3+K)-term identity in the class
# by: w2 2026-12-27 (unit df7a97d75f32)
import argparse, itertools, numpy as np
from scipy.optimize import least_squares
ap = argparse.ArgumentParser(); ap.add_argument('--inv', type=int, default=1); ap.add_argument('--zero00', action='store_true')
ap.add_argument('--starts', type=int, default=100); ap.add_argument('--seed', type=int, default=1); ap.add_argument('--maxnfev', type=int, default=4000)
ap.add_argument('--zeros', default='', help='extra zero cells of the first invariant matrix, e.g. 4,4;0,4 (pi-fixed cells: rows/cols 0 or 4)')
a = ap.parse_args()
n = 5; PER = list(itertools.permutations(range(n))); IDX = np.array(PER)
def sgn(p):
    s = 1
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]: s = -s
    return s
S = np.array([sgn(p) for p in PER])
pi = [0, 2, 3, 1, 4]
orb = {}
for x in range(5):
    for y in range(5):
        o = min([(x, y), (pi[x], pi[y]), (pi[pi[x]], pi[pi[y]])]); orb.setdefault(o, []).append((x, y))
orbs = list(orb.values()); no = len(orbs)
Pm = np.zeros((5, 5))
for i in range(5): Pm[pi[i], i] = 1
nv = 25 + a.inv * no
def build(v):
    z = v[:nv] + 1j * v[nv:]
    A1 = z[:25].reshape(5, 5); A2 = Pm @ A1 @ Pm.T; A3 = Pm @ A2 @ Pm.T
    out = [A1, A2, A3]
    for k in range(a.inv):
        B = np.zeros((5, 5), complex)
        for m, o in enumerate(orbs):
            for (x, y) in o: B[x, y] = z[25 + k * no + m]
        if k == 0 and a.zero00: B[0, 0] = 0
        if k == 0 and a.zeros:
            for cell in a.zeros.split(';'):
                x, y = map(int, cell.split(',')); B[x, y] = 0
        out.append(B)
    return out
def res(v):
    tot = np.zeros(len(PER), complex)
    for A in build(v): tot += np.prod(A[np.arange(n)[None, :], IDX], axis=1)
    d = tot - S; return np.concatenate([d.real, d.imag])
rng = np.random.default_rng(a.seed); best = 1e9
for t in range(a.starts):
    sol = least_squares(res, rng.normal(size=2 * nv), method='lm', max_nfev=a.maxnfev)
    c = float(np.sqrt(2 * sol.cost)); best = min(best, c)
    print(f'start {t} res {c:.4f} best {best:.4f}', flush=True)
print(f'best {best:.6f} terms {3 + a.inv} zero00 {a.zero00} starts {a.starts}')

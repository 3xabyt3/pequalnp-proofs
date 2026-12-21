"""screenwit.model: exact integer semantics of a parsed screen spec (bounded check, all-lengths closure, C repair)."""
import itertools
from fractions import Fraction

LET = [(None, False), (None, True)] + [(c, t) for c in range(3) for t in (False, True)]
# letter index: 0 n=(none,false) 1 t=(none,true) 2+2c K_c 3+2c D_c

def blank(e): return LET[e][0] is None
def clean(w, c): return all(LET[e][1] or LET[e][0] == c for e in w)

def words(maxlen, l3nb=False):
    out = [()]; level = [()]
    for L in range(1, maxlen + 1):
        new = []
        for w in level:
            nb = sum(1 for e in w if blank(e))
            for e in range(8):
                if blank(e) and nb >= 1: continue
                new.append(w + (e,))
        level = new
        out += [w for w in new if not (l3nb and L == 3 and any(blank(e) for e in w))]
    return out

def outer(a, b): return [[a[i] * b[j] for j in range(3)] for i in range(3)]
def madd(X, Y): return [[X[i][j] + Y[i][j] for j in range(3)] for i in range(3)]
def mvec(M, z): return [sum(M[i][j] * z[j] for j in range(3)) for i in range(3)]
def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

def side_mats(S, r, p):
    """S: N,u,v,a[c][k],b[c][k],h[c][k]. Returns list of 8 matrices indexed like LET."""
    N, u, v = S['N'], S['u'], S['v']
    M = [N, madd(N, outer(u, v))]
    for c in range(3):
        F = N
        for k in range(r[c]): F = madd(F, outer(S['a'][c][k], S['b'][c][k]))
        uu = list(u); vv = list(v)
        for k in range(2):
            if p[c] <= k < r[c]: uu = [uu[i] + S['h'][c][k] * S['a'][c][k][i] for i in range(3)]
            if k < p[c]: vv = [vv[i] + S['h'][c][k] * S['b'][c][k][i] for i in range(3)]
        M += [F, madd(F, outer(uu, vv))]
    return M

def mats(spec, W):
    return {s: side_mats(W[s], spec['sides'][s]['r'], spec['sides'][s]['p']) for s in 'AB'}

def score_mat(spec, W, c):
    if spec['score'] == 'p2' and 'P' in W:
        return [[sum(W['P'][c][k][i] * W['Q'][c][k][j] for k in range(2)) for j in range(3)] for i in range(3)]
    return W['C'][c]

def states(spec, M, W, ws):
    al = {(): list(W['x'])}; be = {(): list(W['y'])}
    for w in ws:
        if w == (): continue
        al[w] = mvec(M['A'][w[-1]], al[w[:-1]])
        if spec['rev']: be[w] = mvec(M['B'][w[0]], be[w[1:]] if w[1:] in be else states_b(spec, M, W, w[1:], be))
        else: be[w] = mvec(M['B'][w[-1]], be[w[:-1]])
    return al, be

def states_b(spec, M, W, w, be):
    if w in be: return be[w]
    r = mvec(M['B'][w[0]], states_b(spec, M, W, w[1:], be)); be[w] = r; return r

def zval(spec, W, al, be, c):
    if spec['score'] == 'p2' and 'P' in W:
        return sum(sum(W['P'][c][k][i] * al[i] for i in range(3)) * sum(W['Q'][c][k][i] * be[i] for i in range(3)) for k in range(2))
    C = W['C'][c]
    return sum(C[i][j] * al[i] * be[j] for i in range(3) for j in range(3))

def extras_viol(spec, W, M):
    out = []
    for ex in spec['extras']:
        if ex[0] == 'vec':
            val = W[ex[1]][ex[2]]
            if (val == 0) != (ex[3] == 'z'): out.append(('extra', ex))
        elif ex[0] == 'N':
            z = all(t == 0 for r in W[ex[1]]['N'] for t in r)
            if z != (ex[2] == 'z'): out.append(('extra', ex))
        elif ex[0] == 'T':
            S = W[ex[1]]; z = all(S['u'][i] * S['v'][j] == 0 for i in range(3) for j in range(3))
            if z != (ex[2] == 'z'): out.append(('extra', ex))
        elif ex[0] == 'det':
            d = det3(M[ex[1]][1 if ex[2] else 0])
            if (d == 0) != (ex[3] == 'z'): out.append(('extra', ex))
    for s, pat in spec['detpat'].items():
        for c in range(3):
            if pat[c] == 'x': continue
            d = det3(M[s][3 + 2 * c])
            if (d == 0) != (pat[c] == 'T'): out.append(('det', s, c, d))
    for s, cs in spec['minor'].items():
        for c in cs:
            D = M[s][3 + 2 * c]
            if all(D[i][j] * D[k][l] == D[i][l] * D[k][j] for i in range(3) for k in range(3) for j in range(3) for l in range(3)):
                out.append(('minor', s, c))
    return out

def core_limits(spec, core=3):
    wd = spec['words']
    rej = wd['rej'] if wd['rej'] is not None else core
    acc = wd['acc'] if wd['acc'] is not None else core
    return min(rej, core), min(acc, core)

def check(spec, W, core=3, maxviol=10**9):
    """bounded exact check of the length<=core part. returns list of violations"""
    M = mats(spec, W)
    v = extras_viol(spec, W, M)
    rej, acc = core_limits(spec, core)
    ws = words(max(rej, acc), spec['words']['l3nb'])
    al, be = states(spec, M, W, ws)
    for w in ws:
        for c in range(3):
            cl = clean(w, c)
            if cl and len(w) > acc: continue
            if not cl and len(w) > rej: continue
            z = zval(spec, W, al[w], be[w], c)
            if (z != 0) != cl:
                v.append(('word', w, c, z))
                if len(v) >= maxviol: return v
    return v

# ---------------- all-lengths rejection closure (unclean => z = 0 for every length, <=1 blank)
def _insert(bases, q, v, n):
    bs = bases.setdefault(q, [])
    r = [Fraction(t) for t in v]
    for p, b in bs:
        f = r[p]
        if f: r = [ri - f * bi for ri, bi in zip(r, b)]
    p = next((j for j in range(n) if r[j]), None)
    if p is None: return False
    f = r[p]; r = [ri / f for ri in r]
    for k, (p2, b) in enumerate(bs):
        if b[p]:
            g = b[p]; bs[k] = (p2, [bi - g * ri for bi, ri in zip(b, r)])
    bs.append((p, r)); return True

def closure_ok(spec, W, c, maxlen=None):
    """exact: every unclean word (<=1 blank, any length if maxlen None, l3nb ignored) has z_c = 0.
    forward right reader: state vec(alpha beta^T) under A_e (x) B_e from x y^T, functional <S_c, .>.
    reversed right reader: state S under S -> A_e^T S B_e from S_c, functional x^T S y (word read right to left)."""
    M = mats(spec, W); Sc = score_mat(spec, W, c); x, y = W['x'], W['y']
    A, B = M['A'], M['B']
    if not spec['rev']:
        start = [x[i] * y[j] for i in range(3) for j in range(3)]
        def step(e, s):
            X = [[s[3 * i + j] for j in range(3)] for i in range(3)]
            Y = [[sum(A[e][i][k] * X[k][l] * B[e][j][l] for k in range(3) for l in range(3)) for j in range(3)] for i in range(3)]
            return [Y[i][j] for i in range(3) for j in range(3)]
        def fin(s): return sum(Sc[i][j] * s[3 * i + j] for i in range(3) for j in range(3))
    else:
        # state Y[i][j][k] = a_i R_jk with a = A_w..A_1 x, R = B_1..B_w (27-dim); z = sum S_ij a_i R_jk y_k
        start = [x[i] * (1 if j == k else 0) for i in range(3) for j in range(3) for k in range(3)]
        def step(e, s):
            out = [0] * 27
            for i in range(3):
                for j in range(3):
                    for k in range(3):
                        out[9 * i + 3 * j + k] = sum(A[e][i][i2] * s[9 * i2 + 3 * j + k2] * B[e][k2][k] for i2 in range(3) for k2 in range(3))
            return out
        def fin(s): return sum(Sc[i][j] * s[9 * i + 3 * j + k] * y[k] for i in range(3) for j in range(3) for k in range(3))
    bases = {}; work = []
    if _insert(bases, (0, False, 0), start, len(start)): work.append(((0, False, 0), start))
    while work:
        (nb, bad, L), v = work.pop()
        if maxlen is not None and L >= maxlen: continue
        for e in range(8):
            bl = blank(e)
            if bl and nb: continue
            q2 = (nb + bl, bad or (not LET[e][1] and LET[e][0] != c), (L + 1) if maxlen is not None else 0)
            nv = step(e, v)
            if _insert(bases, q2, nv, len(nv)): work.append((q2, nv))
    for q, bs in bases.items():
        if q[1]:
            for _, s in bs:
                if fin(s) != 0: return False
    return True

def all_lengths_ok(spec, W):
    return all(closure_ok(spec, W, c) for c in range(3))

# ---------------- exact C repair: given A,B,x,y find score matrices
def nullspace(rows, n):
    """rational nullspace basis of rows (list of length-n int/Fraction lists)"""
    R = [[Fraction(t) for t in r] for r in rows]; piv = []; m = 0
    for col in range(n):
        pr = next((i for i in range(m, len(R)) if R[i][col] != 0), None)
        if pr is None: continue
        R[m], R[pr] = R[pr], R[m]
        f = R[m][col]; R[m] = [t / f for t in R[m]]
        for i in range(len(R)):
            if i != m and R[i][col] != 0:
                g = R[i][col]; R[i] = [a - g * b for a, b in zip(R[i], R[m])]
        piv.append(col); m += 1
        if m == len(R): break
    free = [j for j in range(n) if j not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * n; v[f] = Fraction(1)
        for i, pc in enumerate(piv): v[pc] = -R[i][f]
        basis.append(v)
    return basis

def to_int(v):
    from math import gcd
    den = 1
    for t in v: den = den * t.denominator // gcd(den, t.denominator)
    iv = [int(t * den) for t in v]
    g = 0
    for t in iv: g = gcd(g, t)
    return [t // g for t in iv] if g else iv

def rank3(Mx):
    if det3(Mx) != 0: return 3
    if any(Mx[i][j] * Mx[k][l] != Mx[i][l] * Mx[k][j] for i in range(3) for k in range(3) for j in range(3) for l in range(3)): return 2
    return 1 if any(t for r in Mx for t in r) else 0

def factor2(Wm):
    """integer W (rank<=2) -> P,Q with W = sum_k P_k Q_k^T (rank-2 factorization over Z after scaling)."""
    import random
    # columns basis
    cols = [[Wm[i][j] for i in range(3)] for j in range(3)]
    basis = []
    for cv in cols:
        if not any(cv): continue
        test = basis + [cv]
        if len(test) == 1 or _rank_vecs(test) == len(test): basis.append(cv)
        if len(basis) == 2: break
    if not basis: return [[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]]
    # solve W = basis * Qt, Qt rows: for each column j, coefficients
    Q = [[Fraction(0)] * 3 for _ in range(len(basis))]
    for j in range(3):
        cv = cols[j]
        sol = _solve_comb(basis, cv)
        for k in range(len(basis)): Q[k][j] = sol[k]
    P = [list(b) for b in basis]
    while len(P) < 2: P.append([0, 0, 0]); Q.append([Fraction(0)] * 3)
    return P, Q

def _rank_vecs(vs):
    return 3 - len(nullspace([[vs[k][i] for k in range(len(vs))] for i in range(3)], len(vs))) - (3 - len(vs))

def _solve_comb(basis, cv):
    # find coefficients t with sum t_k basis_k = cv
    import itertools
    n = len(basis)
    rows = [[basis[k][i] for k in range(n)] + [-cv[i]] for i in range(3)]
    ns = nullspace(rows, n + 1)
    for v in ns:
        if v[n] != 0: return [t / v[n] for t in v[:n]]
    raise ValueError('not in span')

def repair_scores(spec, W, core=3, tries=60, seed=1):
    """keep A,B,x,y; find P,Q (or C) exactly so the bounded core passes. returns new W or None."""
    import random
    rnd = random.Random(seed)
    M = mats(spec, W)
    rej, acc = core_limits(spec, core)
    ws = words(max(rej, acc), spec['words']['l3nb'])
    al, be = states(spec, M, W, ws)
    W2 = dict(W)
    newS = []
    for c in range(3):
        unc = [w for w in ws if not clean(w, c) and len(w) <= rej]
        cl = [w for w in ws if clean(w, c) and len(w) <= acc]
        rows = [[al[w][i] * be[w][j] for i in range(3) for j in range(3)] for w in unc]
        ns = [to_int(v) for v in nullspace(rows, 9)]
        if not ns: return None
        best = None
        for t in range(tries):
            coef = [rnd.randint(-3, 3) for _ in ns] if t else [1] * len(ns)
            Sv = [sum(cf * v[i] for cf, v in zip(coef, ns)) for i in range(9)]
            Sm = [[Sv[3 * i + j] for j in range(3)] for i in range(3)]
            if spec['score'] == 'p2' and rank3(Sm) > 2:
                if len(ns) == 1: break
                continue
            if all(sum(Sm[i][j] * al[w][i] * be[w][j] for i in range(3) for j in range(3)) != 0 for w in cl):
                best = Sm; break
        if best is None and spec['score'] == 'p2' and len(ns) >= 2:
            # rank<=2 element in a pencil: det(S1 + t S2) cubic in t -> rational roots
            best = _pencil_rank2(ns, al, be, cl)
        if best is None: return None
        newS.append(best)
    if spec['score'] == 'p2':
        P = []; Q = []
        for c in range(3):
            Pc, Qc = factor2(newS[c])
            # scale rationals in Q to integers (P scaled by nothing; z scales by a positive constant per colour)
            from math import gcd
            den = 1
            for row in Qc:
                for t in row: t = Fraction(t); den = den * t.denominator // gcd(den, t.denominator)
            P.append([list(map(int, r)) for r in Pc]); Q.append([[int(Fraction(t) * den) for t in r] for r in Qc])
        W2['P'] = P; W2['Q'] = Q
    else:
        W2['C'] = newS
    return W2

def _pencil_rank2(ns, al, be, cl):
    import random
    rnd = random.Random(7)
    for _ in range(4):
        c1 = [rnd.randint(-3, 3) for _ in ns]; c2 = [rnd.randint(-3, 3) for _ in ns]
        S1 = [sum(a * v[i] for a, v in zip(c1, ns)) for i in range(9)]
        S2 = [sum(a * v[i] for a, v in zip(c2, ns)) for i in range(9)]
        # det(S1 + t S2) as cubic: sample 4 points, interpolate, rational roots
        pts = [(t, det3([[S1[3 * i + j] + t * S2[3 * i + j] for j in range(3)] for i in range(3)])) for t in range(4)]
        import sympy
        T = sympy.symbols('t')
        poly = sympy.interpolate([(a, b) for a, b in pts], T)
        if poly == 0: roots = [0]
        else: roots = [r for r in sympy.Poly(poly, T).all_roots() if r.is_rational]
        for r in roots:
            r = Fraction(int(sympy.fraction(r)[0]), int(sympy.fraction(r)[1]))
            Sv = to_int([Fraction(S1[i]) + r * S2[i] for i in range(9)])
            Sm = [[Sv[3 * i + j] for j in range(3)] for i in range(3)]
            if not any(Sv): continue
            if all(sum(Sm[i][j] * al[w][i] * be[w][j] for i in range(3) for j in range(3)) != 0 for w in cl):
                return Sm
    return None


def c_to_pq(W):
    """replace W['C'] (rank <= 2 integer matrices) by integer P, Q with sum_k P_k Q_k^T = s_c C_c, s_c > 0"""
    from math import gcd
    W = dict(W); C = W.pop('C'); P = []; Q = []
    for c in range(3):
        Pc, Qc = factor2(C[c])
        den = 1
        for row in Qc:
            for t in row:
                t = Fraction(t); den = den * t.denominator // gcd(den, t.denominator)
        P.append([list(map(int, r)) for r in Pc]); Q.append([[int(Fraction(t) * den) for t in r] for r in Qc])
    W['P'] = P; W['Q'] = Q
    return W

def pq_to_c(W):
    W = dict(W)
    W['C'] = [[[sum(W['P'][c][k][i] * W['Q'][c][k][j] for k in range(2)) for j in range(3)] for i in range(3)] for c in range(3)]
    W.pop('P'); W.pop('Q')
    return W

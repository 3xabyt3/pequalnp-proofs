#!/usr/bin/env python3
"""screen99: bounded witness search / exact checker for the rank-one 'screen' family.

usage:
  search.py pA sA pB sB MAXL seed seconds [--out FILE] [--range R] [--hrange H]
  search.py --check FILE [--maxl K]

See README.md in this directory.  Single process, numpy only.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(_v, '1')  # single-threaded BLAS (shared machine)
import sys, json, math, random, time, itertools
from fractions import Fraction
import numpy as np

GUIDE = 50.0  # weight of the singular-value guidance term (cost units)

# letters: index -> (colour or -1 for none, bit)
LETTERS = [(-1, 0), (-1, 1), (0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]


# ---------------------------------------------------------------- words
def words_upto(maxl):
    out, level = [()], [()]
    for _ in range(maxl):
        new = []
        for w in level:
            nb = sum(1 for e in w if LETTERS[e][0] < 0)
            for e in range(8):
                if LETTERS[e][0] < 0 and nb >= 1:
                    continue
                new.append(w + (e,))
        out += new
        level = new
    return out


def is_ok(w, c):
    return all(LETTERS[e][1] == 1 or LETTERS[e][0] == c for e in w)


def bad_letter(e, c):
    return LETTERS[e][1] == 0 and LETTERS[e][0] != c


# ---------------------------------------------------------------- exact helpers
def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def madd(X, Y):
    return [[X[i][j] + Y[i][j] for j in range(3)] for i in range(3)]


def outer(a, b):
    return [[a[i] * b[j] for j in range(3)] for i in range(3)]


def mvec(M, z):
    return [sum(M[i][k] * z[k] for k in range(3)) for i in range(3)]


def side_mats(S, p):
    """S: dict N,u,v,a,b,h (python ints).  Returns 8 matrices indexed like LETTERS."""
    N, u, v = S['N'], S['u'], S['v']
    mats = [None] * 8
    mats[0] = [row[:] for row in N]
    mats[1] = madd(N, outer(u, v))
    for c in range(3):
        a, b, h = S['a'][c], S['b'][c], S['h'][c]
        F = madd(N, outer(a, b))
        if p[c]:
            T = madd(F, outer(u, [v[j] + h * b[j] for j in range(3)]))
        else:
            T = madd(F, outer([u[i] + h * a[i] for i in range(3)], v))
        mats[2 + 2 * c] = F
        mats[3 + 2 * c] = T
    return mats


def det_affine(S, p, c):
    """det(true letter of colour c) = alpha + beta*h  (rank-one update in h)."""
    N, u, v = S['N'], S['u'], S['v']
    a, b = S['a'][c], S['b'][c]
    M0 = madd(madd(N, outer(a, b)), outer(u, v))
    D = outer(u, b) if p[c] else outer(a, v)
    al = det3(M0)
    be = det3(madd(M0, D)) - al
    return al, be


# ---------------------------------------------------------------- exact linear algebra
def nullspace_exact(rows, n):
    basis = []  # (pivot col, row) in RREF
    for r in rows:
        if len(basis) == n:
            break
        if not any(r):
            continue
        v = [Fraction(x) for x in r]
        for col, b in basis:
            f = v[col]
            if f:
                v = [vi - f * bi for vi, bi in zip(v, b)]
        col = next((j for j in range(n) if v[j]), None)
        if col is None:
            continue
        f = v[col]
        v = [vi / f for vi in v]
        nb = []
        for c2, b in basis:
            if b[col]:
                g = b[col]
                b = [bi - g * vi for bi, vi in zip(b, v)]
            nb.append((c2, b))
        basis = nb + [(col, v)]
    piv = {c for c, _ in basis}
    null = []
    for fcol in range(n):
        if fcol in piv:
            continue
        vec = [Fraction(0)] * n
        vec[fcol] = Fraction(1)
        for c, b in basis:
            vec[c] = -b[fcol]
        null.append(vec)
    return null


def to_int_vec(vec):
    den = 1
    for x in vec:
        den = den * x.denominator // math.gcd(den, x.denominator)
    iv = [int(x * den) for x in vec]
    g = 0
    for x in iv:
        g = math.gcd(g, x)
    return [x // g for x in iv] if g else iv


def factor_rank2(W):
    """integer 3x3 W of rank<=2 -> P (2 vecs), Q (2 vecs), D>0 with sum_k P_k Q_k^T = D*W."""
    cols = []
    for j in range(3):
        cand = cols + [j]
        C = [[W[i][jj] for jj in cand] for i in range(3)]
        # rank test via minors
        k = len(cand)
        full = any(
            (C[r[0]][0] if k == 1 else C[r[0]][0] * C[r[1]][1] - C[r[0]][1] * C[r[1]][0]) != 0
            for r in itertools.combinations(range(3), k))
        if full:
            cols = cand
        if len(cols) == 2:
            break
    k = len(cols)
    if k == 0:
        return [[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [0, 0, 0]], 1
    # choose k rows forming invertible minor
    for rr in itertools.combinations(range(3), k):
        Mm = [[Fraction(W[r][c]) for c in cols] for r in rr]
        dm = Mm[0][0] if k == 1 else Mm[0][0] * Mm[1][1] - Mm[0][1] * Mm[1][0]
        if dm:
            break
    # X (k x 3) with W = C X ; solve Mm X = W[rr,:]
    if k == 1:
        inv = [[1 / Mm[0][0]]]
    else:
        inv = [[Mm[1][1] / dm, -Mm[0][1] / dm], [-Mm[1][0] / dm, Mm[0][0] / dm]]
    X = [[sum(inv[a][t] * W[rr[t]][j] for t in range(k)) for j in range(3)] for a in range(k)]
    den = 1
    for row in X:
        for x in row:
            den = den * x.denominator // math.gcd(den, x.denominator)
    P = [[W[i][c] for i in range(3)] for c in cols]
    Q = [[int(x * den) for x in row] for row in X]
    while len(P) < 2:
        P.append([0, 0, 0])
        Q.append([0, 0, 0])
    return P, Q, den


# ---------------------------------------------------------------- exact verification
def parse_bits(sx):
    sx = sx.strip().upper()
    assert len(sx) == 3 and set(sx) <= {'T', 'F'}, 'bad pattern ' + sx
    return [ch == 'T' for ch in sx]


def _isint(x):
    return isinstance(x, int) and not isinstance(x, bool)


def structure_errors(wit):
    errs = []

    def vec(x, n=3):
        return isinstance(x, list) and len(x) == n and all(_isint(t) for t in x)

    for side in ('A', 'B'):
        S = wit.get(side)
        if not isinstance(S, dict):
            errs.append(side + ' missing')
            continue
        if not (isinstance(S.get('N'), list) and len(S['N']) == 3 and all(vec(r) for r in S['N'])):
            errs.append(side + '.N bad')
        for k in ('u', 'v', 'h'):
            if not vec(S.get(k)):
                errs.append(side + '.' + k + ' bad')
        for k in ('a', 'b'):
            if not (isinstance(S.get(k), list) and len(S[k]) == 3 and all(vec(r) for r in S[k])):
                errs.append(side + '.' + k + ' bad')
    for k in ('x', 'y'):
        if not vec(wit.get(k)):
            errs.append(k + ' bad')
    for k in ('P', 'Q'):
        X = wit.get(k)
        if not (isinstance(X, list) and len(X) == 3 and all(
                isinstance(r, list) and len(r) == 2 and all(vec(t) for t in r) for r in X)):
            errs.append(k + ' bad')
    return errs


def closure_rejection_ok(MA, MB, x, y, Wc, c):
    """Exact check that z_c(w)=0 for ALL rejected words (any length, <=1 blank).
    State Y[i,j,k] = L_i * M_jk with M = B_{w1}...B_{wn};  z = sum W_ij Y_ijk y_k."""
    def idx(i, j, k):
        return 9 * i + 3 * j + k

    def step(e, Y):
        A, B = MA[e], MB[e]
        # Y'[i,j,k] = sum_{i',k'} A[i][i'] Y[i',j,k'] B[k'][k]
        T1 = [0] * 27
        for i in range(3):
            for j in range(3):
                for k2 in range(3):
                    T1[idx(i, j, k2)] = sum(A[i][i2] * Y[idx(i2, j, k2)] for i2 in range(3))
        out = [0] * 27
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    out[idx(i, j, k)] = sum(T1[idx(i, j, k2)] * B[k2][k] for k2 in range(3))
        return out

    def norm(v):
        g = 0
        for t in v:
            g = math.gcd(g, t)
        return [t // g for t in v] if g else v

    bases = {}  # state -> RREF rows (pivot, Fraction vec); originals are propagated

    def insert(q, v):
        bs = bases.setdefault(q, [])
        r = [Fraction(t) for t in v]
        for p, b in bs:
            f = r[p]
            if f:
                r = [ri - f * bi for ri, bi in zip(r, b)]
        p = next((j for j in range(27) if r[j]), None)
        if p is None:
            return None
        f = r[p]
        r = [ri / f for ri in r]
        for k, (p2, b) in enumerate(bs):
            if b[p]:
                g = b[p]
                bs[k] = (p2, [bi - g * ri for bi, ri in zip(b, r)])
        bs.append((p, r))
        return v

    Y0 = [0] * 27
    for i in range(3):
        for j in range(3):
            Y0[idx(i, j, j)] = x[i]
    work = []
    v = insert((0, 0), norm(Y0))
    if v is not None:
        work.append(((0, 0), v))
    while work:
        (nb, bad), v = work.pop()
        for e in range(8):
            blank = LETTERS[e][0] < 0
            if blank and nb:
                continue
            q2 = (nb + (1 if blank else 0), bad or bad_letter(e, c))
            nv = insert(q2, norm(step(e, v)))
            if nv is not None:
                work.append((q2, nv))
    for q, bs in bases.items():
        if not q[1]:
            continue
        for _, Y in bs:
            z = sum(Wc[i][j] * Y[idx(i, j, k)] * y[k]
                    for i in range(3) for j in range(3) for k in range(3))
            if z:
                return False
    return True


def verify(wit, maxl=None, all_lengths=True, verbose=True):
    """Exact check.  Returns (ok_bounded, n_violations, ok_all_lengths or None, messages)."""
    msgs = []
    errs = structure_errors(wit)
    if errs:
        return False, None, None, ['STRUCTURE: ' + '; '.join(errs)]
    pA, sA, pB, sB = (parse_bits(wit[k]) for k in ('pA', 'sA', 'pB', 'sB'))
    if maxl is None:
        maxl = int(wit.get('maxl', 3))
    nviol = 0
    for side, p, s in (('A', pA, sA), ('B', pB, sB)):
        M = side_mats(wit[side], p)
        for c in range(3):
            d = det3(M[3 + 2 * c])
            if (d == 0) != s[c]:
                nviol += 1
                msgs.append('det %s colour %d true letter = %d but s=%s' % (side, c, d, s[c]))
    MA, MB = side_mats(wit['A'], pA), side_mats(wit['B'], pB)
    x, y, P, Q = wit['x'], wit['y'], wit['P'], wit['Q']
    words = words_upto(maxl)
    Ls, Rs = {(): x}, {(): y}
    for w in words[1:]:
        Ls[w] = mvec(MA[w[-1]], Ls[w[:-1]])
        Rs[w] = mvec(MB[w[0]], Rs[w[1:]])
    acc_len = min(3, maxl)
    nconds = 0
    for w in words:
        Lw, Rw = Ls[w], Rs[w]
        for c in range(3):
            z = sum(sum(P[c][k][i] * Lw[i] for i in range(3)) * sum(Q[c][k][i] * Rw[i] for i in range(3))
                    for k in range(2))
            okc = is_ok(w, c)
            if not okc:
                nconds += 1
                if z != 0:
                    nviol += 1
                    if len(msgs) < 12:
                        msgs.append('reject fails: word %s colour %d z=%d' % (fmt_word(w), c, z))
            elif len(w) <= acc_len:
                nconds += 1
                if z == 0:
                    nviol += 1
                    if len(msgs) < 12:
                        msgs.append('accept fails: word %s colour %d z=0' % (fmt_word(w), c))
    msgs.append('words=%d (len<=%d, <=1 blank), word-conditions=%d' % (len(words), maxl, nconds))
    allok = None
    if all_lengths:
        allok = True
        for c in range(3):
            Wc = [[sum(P[c][k][i] * Q[c][k][j] for k in range(2)) for j in range(3)] for i in range(3)]
            if not closure_rejection_ok(MA, MB, x, y, Wc, c):
                allok = False
                msgs.append('all-lengths rejection fails for colour %d' % c)
    return nviol == 0, nviol, allok, msgs


def fmt_word(w):
    return '[' + ' '.join(('_' if LETTERS[e][0] < 0 else str(LETTERS[e][0])) + ('T' if LETTERS[e][1] else 'F')
                          for e in w) + ']'


# ---------------------------------------------------------------- search
class Problem:
    def __init__(self, pA, sA, pB, sB, maxl, R, HR):
        self.p = {'A': pA, 'B': pB}
        self.s = {'A': sA, 'B': sB}
        self.maxl, self.R, self.HR = maxl, R, HR
        self.words = words_upto(maxl)
        widx = {w: i for i, w in enumerate(self.words)}
        self.nw = len(self.words)
        self.levels = []
        for n in range(1, maxl + 1):
            ids = [i for i, w in enumerate(self.words) if len(w) == n]
            ws = [self.words[i] for i in ids]
            self.levels.append((np.array(ids), np.array([w[-1] for w in ws]),
                                np.array([widx[w[:-1]] for w in ws]),
                                np.array([w[0] for w in ws]),
                                np.array([widx[w[1:]] for w in ws])))
        acc_len = min(3, maxl)
        self.rej = [np.array([not is_ok(w, c) for w in self.words]) for c in range(3)]
        self.acc = [np.array([is_ok(w, c) and len(w) <= acc_len for w in self.words]) for c in range(3)]
        self.nacc = [int(a.sum()) for a in self.acc]
        self.rej_idx = [np.nonzero(r)[0] for r in self.rej]
        # kernel directions: primitive integer vectors in [-3,3]^3 up to sign
        rs = []
        for r in itertools.product(range(-3, 4), repeat=3):
            if r <= (0, 0, 0):
                continue
            if math.gcd(math.gcd(abs(r[0]), abs(r[1])), abs(r[2])) != 1:
                continue
            rs.append(r)
        self.rint = rs
        rf = np.array(rs, dtype=float)
        self.rf = rf / np.linalg.norm(rf, axis=1)[:, None]
        self.nr = len(rs)
        cons, cand = [], []
        for kind in 'RL':
            for r, rfv in zip(rs, self.rf):
                C = np.zeros((3, 9))
                for t in range(3):
                    for u in range(3):
                        if kind == 'R':
                            C[t, 3 * t + u] = rfv[u]   # (W r)_t = 0
                        else:
                            C[t, 3 * u + t] = rfv[u]   # (r^T W)_t = 0
                cons.append(C)
                cand.append((kind, r))
        self.cons = np.array(cons)
        self.cand = cand
        self.ncons = len(cand)

    # ---- parameters
    def repair(self, side, S, cols):
        p, s, HR = self.p[side], self.s[side], self.HR
        for c in cols:
            al, be = det_affine(S, p, c)
            h = S['h'][c]
            if s[c]:
                if be == 0:
                    if al != 0:
                        return False
                else:
                    if al % be:
                        return False
                    h = -al // be
                    if abs(h) > HR:
                        return False
            else:
                if al + be * h == 0:
                    cand = [t for t in range(-HR, HR + 1) if al + be * t != 0]
                    if not cand:
                        return False
                    h = random.choice(cand)
            S['h'][c] = h
        return True

    def h_free(self, side, S, c):
        if not self.s[side][c]:
            return True
        _, be = det_affine(S, self.p[side], c)
        return be == 0

    def rand_side(self, side):
        R = self.R
        ri = lambda: random.randint(-R, R)
        while True:
            S = {'N': [[ri() for _ in range(3)] for _ in range(3)], 'u': [ri() for _ in range(3)],
                 'v': [ri() for _ in range(3)], 'a': [None] * 3, 'b': [None] * 3,
                 'h': [random.randint(-self.HR, self.HR) for _ in range(3)]}
            good = True
            for c in range(3):
                for _ in range(200):
                    S['a'][c] = [ri() for _ in range(3)]
                    S['b'][c] = [ri() for _ in range(3)]
                    if self.repair(side, S, [c]):
                        break
                else:
                    good = False
                    break
            if good:
                return S

    def rand_state(self):
        ri = lambda: random.randint(-self.R, self.R)
        return {'A': self.rand_side('A'), 'B': self.rand_side('B'),
                'x': [ri() for _ in range(3)], 'y': [ri() for _ in range(3)]}

    def propose(self, st):
        st2 = json.loads(json.dumps(st))
        R = self.R
        k = random.randrange(80)
        if k >= 74:
            key = 'x' if k < 77 else 'y'
            i = random.randrange(3)
            st2[key][i] = self.newval(st2[key][i], R)
            return st2
        side = 'A' if k < 37 else 'B'
        k %= 37
        S = st2[side]
        if k < 9:
            S['N'][k // 3][k % 3] = self.newval(S['N'][k // 3][k % 3], R)
            cols = [0, 1, 2]
        elif k < 15:
            key = 'u' if k < 12 else 'v'
            i = (k - 9) % 3
            S[key][i] = self.newval(S[key][i], R)
            cols = [0, 1, 2]
        elif k < 33:
            key = 'a' if k < 24 else 'b'
            c, i = divmod((k - 15) % 9, 3)
            S[key][c][i] = self.newval(S[key][c][i], R)
            cols = [c]
        else:
            c = random.randrange(3)
            if not self.h_free(side, S, c):
                return None
            S['h'][c] = self.newval(S['h'][c], self.HR)
            cols = [c]
        if not self.repair(side, S, cols):
            return None
        return st2

    @staticmethod
    def newval(old, R):
        if random.random() < 0.6:
            v = old + random.choice((-1, 1))
            if -R <= v <= R:
                return v
        while True:
            v = random.randint(-R, R)
            if v != old:
                return v

    # ---- float evaluation
    def states(self, st):
        MA = np.array(side_mats(st['A'], self.p['A']), dtype=float)
        MB = np.array(side_mats(st['B'], self.p['B']), dtype=float)
        L = np.zeros((self.nw, 3))
        Rr = np.zeros((self.nw, 3))
        L[0] = st['x']
        Rr[0] = st['y']
        for ids, last, pre, first, suf in self.levels:
            L[ids] = np.einsum('nij,nj->ni', MA[last], L[pre])
            Rr[ids] = np.einsum('nij,nj->ni', MB[first], Rr[suf])
        return L, Rr

    def evaluate(self, st):
        L, Rr = self.states(st)
        T = (L[:, :, None] * Rr[:, None, :]).reshape(self.nw, 9)
        nrm = np.linalg.norm(T, axis=1)
        Tn = T / np.where(nrm > 0, nrm, 1.0)[:, None]
        total, choice, per = 0, [], []
        for c in range(3):
            cc, ch, _ = self.eval_colour(Tn, c)
            total += cc
            choice.append(ch)
            per.append(cc)
        return total, choice, per

    def eval_colour(self, Tn, c):
        """Annealing cost for colour c.
        Candidates: W in the annihilator of ALL rejected rows with W r = 0 or r^T W = 0 (small integer r),
        or a generic annihilator element with det 0.  If some candidate exists exactly (smallest singular
        value < 1e-9), cost = number of accepted rows it kills (an honest violation count).  Otherwise
        cost = nacc (the W = 0 count) + GUIDE * (closeness of the stacked [rejected; W r = 0] system to
        singularity) + GUIDE more if the rejected rows alone are not yet singular (log10 sigma_min scale)."""
        X = Tn[self.rej[c]]
        nacc = self.nacc[c]
        if X.shape[0] > 9:
            X = np.linalg.qr(X, mode='r')
        X = X / max(np.abs(X).max(), 1e-300)   # scale so singular values are relative
        Xp = np.zeros((9, 9))
        Xp[:X.shape[0]] = X
        _, s0, v0 = np.linalg.svd(Xp)
        if s0[-1] > 1e-9:   # rejected rows span everything: only W = 0 (cost nacc) + guidance
            g0 = min(1.0, max(0.0, (math.log10(s0[-1]) + 12.0) / 12.0))
            return nacc + GUIDE * (1.0 + g0), None, float(s0[-1])
        stack = np.concatenate([np.broadcast_to(Xp, (self.ncons, 9, 9)), self.cons], axis=1)
        _, s, vh = np.linalg.svd(stack, full_matrices=True)    # s: (ncons, 9)
        smin = s[:, -1]
        Ac = Tn[self.acc[c]]
        best, bestch = None, None
        exact = np.nonzero(smin < 1e-9)[0]
        if len(exact):
            nul = s < 1e-9                                       # (ncons, 9) null directions
            g = np.random.randn(len(exact), 9) * nul[exact]
            Ws = np.einsum('nk,nkd->nd', g, vh[exact])
            Ws /= np.linalg.norm(Ws, axis=1)[:, None]
            zc = (np.abs(Ac @ Ws.T) < 1e-9).sum(axis=0)
            j = int(np.argmin(zc))
            best, bestch = int(zc[j]), self.cand[int(exact[j])]
        # generic annihilator element (no kernel constraint) with det 0
        k0 = int((s0 < 1e-9).sum())
        if k0:
            W = np.random.randn(k0) @ v0[9 - k0:]
            W /= np.linalg.norm(W)
            if abs(np.linalg.det(W.reshape(3, 3))) < 1e-9:
                z = int((np.abs(Ac @ W) < 1e-9).sum())
                if best is None or z < best:
                    best, bestch = z, ('gen', None)
        if best is not None:
            return min(best, nacc), (bestch if best < nacc else None), 0.0
        sm = float(smin.min())
        guide = GUIDE * min(1.0, max(0.0, (math.log10(max(sm, 1e-300)) + 12.0) / 12.0))
        return nacc + guide, None, sm

    # ---- exact construction
    def exact_states(self, st):
        MA, MB = side_mats(st['A'], self.p['A']), side_mats(st['B'], self.p['B'])
        Ls, Rs = [None] * self.nw, [None] * self.nw
        Ls[0], Rs[0] = list(st['x']), list(st['y'])
        for ids, last, pre, first, suf in self.levels:
            for i, e, pi, f, si in zip(ids, last, pre, first, suf):
                Ls[i] = mvec(MA[e], Ls[pi])
                Rs[i] = mvec(MB[f], Rs[si])
        T = [[Ls[w][i] * Rs[w][j] for i in range(3) for j in range(3)] for w in range(self.nw)]
        return T

    def exact_count(self, T, c, Wv):
        n = 0
        for i in range(self.nw):
            if self.rej[c][i] or self.acc[c][i]:
                z = sum(ti * wi for ti, wi in zip(T[i], Wv))
                n += (z != 0) if self.rej[c][i] else (z == 0)
        return n

    def exact_colour(self, T, c, ch, tries=40):
        """ch = (selected word indices, kind, r).  Returns (W int 3x3 with det 0, exact #violations)."""
        zero = [[0] * 3 for _ in range(3)]
        best = (zero, self.exact_count(T, c, [0] * 9))
        if ch is None:
            return best
        kind, r = ch
        rows = []
        if kind in ('R', 'L'):
            for t in range(3):
                row = [0] * 9
                for u in range(3):
                    if kind == 'R':
                        row[3 * t + u] = r[u]   # (W r)_t
                    else:
                        row[3 * u + t] = r[u]   # (r^T W)_t
                rows.append(row)
        rows += [T[i] for i in range(self.nw) if self.rej[c][i]]
        null = nullspace_exact(rows, 9)
        if not null:
            return best
        for t in range(tries):
            coef = [1] if len(null) == 1 else [random.randint(-3, 3) for _ in null]
            if not any(coef):
                continue
            Wv = to_int_vec([sum(cf * nv[k] for cf, nv in zip(coef, null)) for k in range(9)])
            if not any(Wv):
                continue
            W = [Wv[0:3], Wv[3:6], Wv[6:9]]
            if det3(W) != 0:
                continue
            z = self.exact_count(T, c, Wv)
            if z < best[1]:
                best = (W, z)
                if z == 0 or len(null) == 1:
                    break
        return best

    def build_witness(self, st, choice, fcost=None):
        T = self.exact_states(st)
        P, Q, total = [], [], 0
        for c in range(3):
            W, z = self.exact_colour(T, c, choice[c])
            if z and choice[c] is not None and (fcost is None or z > fcost[c]):
                for ch in [('gen', None)] + self.cand:
                    W2, z2 = self.exact_colour(T, c, ch, tries=10)
                    if z2 < z:
                        W, z = W2, z2
                    if z == 0:
                        break
            total += z
            Pc, Qc, _ = factor_rank2(W)
            P.append(Pc)
            Q.append(Qc)
        wit = {'pA': self.pat('A', 'p'), 'sA': self.pat('A', 's'), 'pB': self.pat('B', 'p'),
               'sB': self.pat('B', 's'), 'maxl': self.maxl,
               'A': st['A'], 'B': st['B'], 'x': st['x'], 'y': st['y'], 'P': P, 'Q': Q}
        return wit, total

    def pat(self, side, k):
        return ''.join('T' if t else 'F' for t in getattr(self, k)[side])


def dump(wit):
    lines = ['{']
    keys = list(wit.keys())
    for i, k in enumerate(keys):
        lines.append('  %s: %s%s' % (json.dumps(k), json.dumps(wit[k]), ',' if i < len(keys) - 1 else ''))
    lines.append('}')
    return '\n'.join(lines)


def search(argv):
    opts = {'--out': None, '--range': '3', '--hrange': '6'}
    pos = []
    i = 0
    while i < len(argv):
        if argv[i] in opts:
            opts[argv[i]] = argv[i + 1]
            i += 2
        else:
            pos.append(argv[i])
            i += 1
    if len(pos) != 7:
        print(__doc__)
        sys.exit(2)
    pA, sA, pB, sB = (parse_bits(t) for t in pos[:4])
    maxl, seed, secs = int(pos[4]), int(pos[5]), float(pos[6])
    random.seed(seed)
    np.random.seed(seed % (2 ** 32))
    prob = Problem(pA, sA, pB, sB, maxl, int(opts['--range']), int(opts['--hrange']))
    t0 = time.time()
    print('# screen99 %s %s %s %s MAXL=%d seed=%d secs=%g words=%d accept-conds=%d reject-conds=%d'
          % (pos[0], pos[1], pos[2], pos[3], maxl, seed, secs, prob.nw, sum(prob.nacc),
             sum(int(r.sum()) for r in prob.rej)), flush=True)
    best_cost, best_st, best_ch = None, None, None
    nevals, restarts, exact_fail = 0, 0, 0
    T0, T1, ITER = 3.0, 0.05, 3000
    deadline = t0 + secs
    while time.time() < deadline:
        restarts += 1
        cur = prob.rand_state()
        cc, cch, cper = prob.evaluate(cur)
        nevals += 1
        for it in range(ITER):
            if it % 50 == 0 and time.time() >= deadline:
                break
            temp = T0 * (T1 / T0) ** (it / ITER)
            nst = prob.propose(cur)
            if nst is None:
                continue
            nc, nch, nper = prob.evaluate(nst)
            nevals += 1
            if nc <= cc or random.random() < math.exp(-(nc - cc) / temp):
                cur, cc, cch, cper = nst, nc, nch, nper
                if nc == 0:
                    wit, tot = prob.build_witness(cur, cch)
                    ok, nv, allok, msgs = verify(wit, maxl, all_lengths=True)
                    if ok:
                        el = time.time() - t0
                        print('# found after %.1fs, %d evals (%.3f ms/eval)' % (el, nevals, 1000 * el / nevals))
                        print('# all-lengths rejection (exact closure): %s' % ('PASS' if allok else 'FAIL'))
                        print('WITNESS')
                        print(dump(wit), flush=True)
                        if opts['--out']:
                            with open(opts['--out'], 'w') as f:
                                f.write('WITNESS\n' + dump(wit) + '\n')
                        return 0
                    exact_fail += 1
                    cc = max(1, tot)
                if best_cost is None or cc < best_cost:
                    best_cost, best_st, best_ch, best_per = cc, cur, cch, cper
        if best_cost is None or cc < best_cost:
            best_cost, best_st, best_ch, best_per = cc, cur, cch, cper
    el = time.time() - t0
    print('# evals=%d restarts=%d float-zero-but-exact-fail=%d time=%.1fs (%.3f ms/eval)'
          % (nevals, restarts, exact_fail, el, 1000 * el / max(1, nevals)))
    if best_st is not None:
        wit, tot = prob.build_witness(best_st, best_ch, best_per)
        ok, nv, _, _ = verify(wit, maxl, all_lengths=False)
        print('# best float cost=%.2f; exact rebuild of best assignment: %d violated conditions' % (best_cost, nv))
        if opts['--out']:
            with open(opts['--out'], 'w') as f:
                f.write('BEST %d\n' % nv + dump(wit) + '\n')
        best_cost = nv  # report the exactly verified count of a concrete assignment
    print('NONE best=%s ' % best_cost, flush=True)
    return 1


def check(argv):
    path = argv[0]
    maxl = None
    if '--maxl' in argv:
        maxl = int(argv[argv.index('--maxl') + 1])
    txt = open(path).read()
    wit = json.loads(txt[txt.index('{'):txt.rindex('}') + 1])
    ok, nv, allok, msgs = verify(wit, maxl, all_lengths=True)
    for m in msgs:
        print('# ' + m)
    if ok:
        print('CHECK PASS (bounded, maxl=%s); all-lengths rejection: %s'
              % (maxl if maxl is not None else wit.get('maxl', 3), 'PASS' if allok else 'FAIL'))
        return 0
    print('CHECK FAIL violations=%s; all-lengths rejection: %s'
          % (nv, {True: 'PASS', False: 'FAIL', None: 'n/a'}[allok]))
    return 1


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == '--check':
        sys.exit(check(sys.argv[2:]))
    sys.exit(search(sys.argv[1:]))

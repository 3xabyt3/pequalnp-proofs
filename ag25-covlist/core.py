"""covlist core: data, exact integer checks, DFS simulation (mirror of the Lean dfs in CovList.lean)."""
import sys, itertools
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'lib'))
M = [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
NR, NC = 25, 30
F30 = (1 << 30) - 1
def al(i, j): return not (M[i] >> j) & 1
okm = [(~M[i]) & F30 for i in range(NR)]          # allowed columns of row i
alm = [sum(1 << i for i in range(NR) if al(i, j)) for j in range(NC)]  # allowed rows of column j
def C(X):
    c = F30
    for i in range(NR):
        if X >> i & 1: c &= okm[i]
    return c
def rows_of(c):
    return sum(1 << i for i in range(NR) if okm[i] & c == c)
A1 = {0,1,5,6,13,23}; A2 = {2,4,7,8,12,19,23,24,28}
B1 = {1,3,7}; Bc = C(sum(1 << i for i in B1)); B2 = {j for j in range(NC) if Bc >> j & 1}
S = sorted(A2 & B2)
R = {k: [i for i in range(NR) if al(i, k) and not (i in A1 and k in A2) and not (i in B1 and k in B2)] for k in range(NC)}
Rm = [sum(1 << i for i in R[k]) for k in range(NC)]
Smask = sum(1 << s for s in S)

def u(t, k, X):
    if Rm[k] & ~X == 0: return 6
    if any(Rm[k] & ~(X | alm[j]) == 0 for j in S): return t
    return 2

def weight(T, b, t, X):
    """p t X = sum_{k in C X} (sum_{i in X} T[i][k] + u t k X * b[k])"""
    c = C(X); s = 0
    for k in range(NC):
        if c >> k & 1:
            s += sum(T[i][k] for i in range(NR) if X >> i & 1) + u(t, k, X) * b[k]
    return s

def total(T, b):
    return sum((sum(T[i][k] for i in R[k]) + 6 * b[k]) if R[k] else 0 for k in range(NC))

_blocks = None
def closed_sets():
    """all closed row sets X (maximal rectangles) as (rowmask, colmask)"""
    global _blocks
    if _blocks is None:
        import ag25
        _blocks = [(p, l) for p, l in ag25.blocks()]
    return _blocks

def pat(j, X):
    return sum(1 << n for n, i in enumerate(R[j]) if X >> i & 1)

def class_members(j):
    return [p for p, l in closed_sets() if l & Smask == 1 << j]

def vtable(T, b, t, j):
    """V(Q) = 1 + max{p t X : X in class j, pat X ⊇ Q}, 0 if none (monotone)"""
    n = len(R[j]); V = [0] * (1 << n)
    for X in class_members(j):
        P = pat(j, X); w = weight(T, b, t, X) + 1
        if w > V[P]: V[P] = w
    for bit in range(n):
        for Q in range(1 << n):
            if not Q >> bit & 1 and V[Q | 1 << bit] > V[Q]: V[Q] = V[Q | 1 << bit]
    return V

def list_max(V, n, L):
    """max over ordered partitions of FULL into L pieces, all V>0, of sum V - L (None if none)"""
    full = (1 << n) - 1; best = None
    if L == 1:
        return V[full] - 1 if V[full] else None
    if L == 2:
        for A in range(1 << n):
            a, c = V[A], V[full & ~A]
            if a and c and (best is None or a + c - 2 > best): best = a + c - 2
        return best
    # L == 3 via F2(Q) = max_{A ⊆ Q} V(A)+V(Q\A)
    for A in range(1 << n):
        if not V[A]: continue
        Q = full & ~A; B = Q
        while True:
            vb, vc = V[B], V[Q & ~B]
            if vb and vc:
                s = V[A] + vb + vc - 3
                if best is None or s > best: best = s
            if B == 0: break
            B = (B - 1) & Q
    return best

class Ent:
    __slots__ = ('r', 'fl', 'pa')
    def __init__(s, r, fl, pa): s.r, s.fl, s.pa = r, fl, pa

def make_order(j, order='rj_first', T=None):
    """entries: forced-out rows (fl 2) first, then free rows. j None = all rows free (g mode)."""
    if j is None:
        free = list(range(NR)); forced = []; Rj = []
    else:
        forced = [i for i in range(NR) if not al(i, j)]
        Rj = R[j]; free = [i for i in range(NR) if al(i, j)]
    if T is not None:
        rw = {i: sum(T[i]) for i in free}
    else:
        rw = {i: 0 for i in free}
    if order == 'rj_first':
        a = sorted([i for i in free if i in Rj], key=lambda i: -rw[i])
        bb = sorted([i for i in free if i not in Rj], key=lambda i: -rw[i])
        fr = a + bb
    elif order == 'rj_last':
        a = sorted([i for i in free if i in Rj], key=lambda i: -rw[i])
        bb = sorted([i for i in free if i not in Rj], key=lambda i: -rw[i])
        fr = bb + a
    else:
        fr = sorted(free, key=lambda i: -rw[i])
    full = (1 << len(Rj)) - 1
    ents = [Ent(i, 2, full) for i in forced]
    for i in fr:
        pa = full & ~(1 << Rj.index(i)) if i in Rj else full
        ents.append(Ent(i, 1, pa))
    return ents

def simulate(T, b, t, j, V, ents, nonempty=False, limit=None):
    """mirror of the Lean dfs. V: list (pattern table, V[P]-1 = cap) or int (constant V).
    Returns (ok, nodes). Bound at a node = sum_{k in E} (2b_k + Sw_k + Rest_k + (t-2) b_k [Z3_k] + (6-t) b_k [Z6_k])."""
    n = len(ents)
    # suffix row-weight sums per column
    rest = [[0] * NC for _ in range(n + 1)]
    for idx in range(n - 1, -1, -1):
        e = ents[idx]
        for k in range(NC):
            rest[idx][k] = rest[idx + 1][k] + (T[e.r][k] if e.fl != 2 else 0)
    Sp = [x for x in S]
    sprime = 0 if j is None else Smask & ~(1 << j)
    Vconst = V if isinstance(V, int) else None
    full = (1 << (len(R[j]) if j is not None else 0)) - 1
    cnt = [0]
    Efull = F30
    live = []
    for idx in range(n + 1):
        lv = sprime
        for e in ents[idx:]:
            if e.fl != 2: lv &= okm[e.r]
        live.append(lv)
    def bound(E, Sw, Z6, Y, idx):
        Z3 = 0
        for y in Y: Z3 |= y
        s = 0
        k = 0
        EE = E
        while EE:
            if EE & 1:
                s += 2 * b[k] + Sw[k] + rest[idx][k]
                if Z3 >> k & 1: s += (t - 2) * b[k]
                if Z6 >> k & 1: s += (6 - t) * b[k]
            EE >>= 1; k += 1
        return s
    def cap(Pm):
        return Vconst if Vconst is not None else V[Pm]
    sys.setrecursionlimit(10000)
    def dfs(idx, E, Sw, Z6, Y, Pm, Xl, I):
        cnt[0] += 1
        if limit and cnt[0] > limit: raise RuntimeError('limit')
        bd = bound(E, Sw, Z6, Y, idx)
        if idx == n:
            if bd + 1 <= cap(Pm): return True
            if E & sprime: return True
            if nonempty and E == Efull: return True
            return False
        if bd + 1 <= cap(Pm): return True
        if E & live[idx]: return True
        e = ents[idx]; r = e.r
        ok = True
        if e.fl != 2:
            E2 = E & okm[r]
            if not any(E2 & x == 0 for x in Xl):
                Sw2 = [Sw[k] + T[r][k] for k in range(NC)]
                ok = dfs(idx + 1, E2, Sw2, Z6, Y, Pm, Xl, I | 1 << r)
        if not ok: return False
        # exclude
        notin = F30 & ~sum(1 << k for k in range(NC) if r in R[k])   # columns k with r not in R k
        Z6b = Z6 & notin
        Yb = tuple(y if al(r, jj) else y & notin for y, jj in zip(Y, Sp))
        if e.fl == 2:
            return dfs(idx + 1, E, Sw, Z6b, Yb, Pm & e.pa, Xl, I)
        em = F30 & ~okm[r]
        if E & em == 0: return True
        return dfs(idx + 1, E, Sw, Z6b, Yb, Pm & e.pa, [em] + Xl, I)
    ok = dfs(0, F30, [0] * NC, F30, tuple(F30 for _ in S), full, [], 0)
    return ok, cnt[0]

def tri_count(V, H, L, n=12):
    """mirror of AG25L.tri2 / tri3 from (n, 0, ..): returns (ok, nodes)"""
    cnt = [0]
    def good(ps):
        vs = [V[p] for p in ps]
        return any(v == 0 for v in vs) or sum(vs) <= H
    def rec(n, ps):
        cnt[0] += 1
        if good(ps): return True
        if n == 0: return False
        b = 1 << (n - 1)
        for i in range(L):
            q = list(ps); q[i] |= b
            if not rec(n - 1, q): return False
        return True
    ok = rec(n, [0] * L)
    return ok, cnt[0]

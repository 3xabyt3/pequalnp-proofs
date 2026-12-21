"""screenwit.conv: search3g PARAMS (147 full / 156 p2) -> screenwit witness dict."""
import re

def from_search3g(text, score):
    m = re.findall(r'^PARAMS (.*)$', text, re.M)
    P = [int(t) for t in m[-1].split()]
    def side(off):
        S = {'N': [P[off + 3 * i: off + 3 * i + 3] for i in range(3)], 'u': P[off + 9:off + 12], 'v': P[off + 12:off + 15],
             'a': [], 'b': [], 'h': []}
        for c in range(3):
            o = off + 15 + 14 * c
            S['a'].append([P[o:o + 3], P[o + 3:o + 6]]); S['b'].append([P[o + 6:o + 9], P[o + 9:o + 12]]); S['h'].append([P[o + 12], P[o + 13]])
        return S
    W = {'A': side(0), 'B': side(57), 'x': P[114:117], 'y': P[117:120]}
    if score == 'p2':
        W['P'] = [[P[120 + 6 * c + 3 * k:123 + 6 * c + 3 * k] for k in range(2)] for c in range(3)]
        W['Q'] = [[P[138 + 6 * c + 3 * k:141 + 6 * c + 3 * k] for k in range(2)] for c in range(3)]
    else:
        W['C'] = [[P[120 + 9 * c + 3 * i:123 + 9 * c + 3 * i] for i in range(3)] for c in range(3)]
    return W

def _det(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))

def _inv_unimod(G):
    d = _det(G)
    adj = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            m = [[G[r][c] for c in range(3) if c != j] for r in range(3) if r != i]
            adj[j][i] = ((-1) ** (i + j)) * (m[0][0] * m[1][1] - m[0][1] * m[1][0])
    return [[adj[i][j] // d for j in range(3)] for i in range(3)]

def unimodular_to(x, target):
    """G in GL3(Z) with G x = target (x primitive), small entries by search"""
    import itertools
    rng = range(-3, 4)
    vecs = list(itertools.product(rng, repeat=3))
    dot = lambda r: sum(a * b for a, b in zip(r, x))
    rows = [[r for r in vecs if dot(r) == t] for t in target]
    best = None
    for r0 in rows[0][:400]:
        for r1 in rows[1][:400]:
            for r2 in rows[2][:400]:
                G = [list(r0), list(r1), list(r2)]
                if abs(_det(G)) == 1:
                    s = sum(abs(t) for r in G for t in r)
                    if best is None or s < best[0]: best = (s, G)
            if best and best[0] <= 4: break
        if best and best[0] <= 4: break
    return best[1] if best else None

def change_basis(W, side, G):
    """conjugate one side by G (unimodular): A -> G A G^-1, x/y -> G x, a,u -> G a, b,v -> G^-T b, score rows -> G^-T"""
    Gi = _inv_unimod(G)
    mv = lambda M, v: [sum(M[i][j] * v[j] for j in range(3)) for i in range(3)]
    mt = lambda M: [[M[j][i] for j in range(3)] for i in range(3)]
    GiT = mt(Gi)
    mm = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    import copy
    W = copy.deepcopy(W); S = W[side]
    S['N'] = mm(mm(G, S['N']), Gi); S['u'] = mv(G, S['u']); S['v'] = mv(GiT, S['v'])
    for c in range(3):
        for k in range(2):
            S['a'][c][k] = mv(G, S['a'][c][k]); S['b'][c][k] = mv(GiT, S['b'][c][k])
    vx = 'x' if side == 'A' else 'y'
    W[vx] = mv(G, W[vx])
    if 'P' in W:
        key = 'P' if side == 'A' else 'Q'
        W[key] = [[mv(GiT, W[key][c][k]) for k in range(2)] for c in range(3)]
    else:
        # C_c -> G^-T C_c (side A) or C_c G^-1 (side B)
        W['C'] = [mm(GiT, C) if side == 'A' else mm(C, Gi) for C in W['C']]
    return W

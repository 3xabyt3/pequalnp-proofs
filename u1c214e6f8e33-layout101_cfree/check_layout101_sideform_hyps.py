# tool: exact checker of the non-word hypotheses of the layout-101 thread3d SIDE-form pieces (9599c59ba9f4 / 1c214e6f8e33 / b3220b9f7dcc
#       family): side A x and side B y (clauses 1-4), A blank visible after every D c, the K-structure exclusion clause,
#       det A(e,true) != 0, det B(U) = 0 with B(U) not rank <= 1, gauges x1 = 0 / y1 != 0 (reported only).
# in:  one or more dump files printed by an lr3g-family checker in verbose check mode (lr9599 / lr1c21 `check`), i.e. lines
#      'A(blank,F) = [[..]]', 'A(red,T) = ..', 'x=[..] y=[..]' (letters blank/red/blue/green x F/T = Z,U,K c,D c).
# out: one line per hypothesis 'OK'/'FAIL' + why; last line ALLHYPS OK|FAIL (word/score conditions NOT checked: use the lr check)
# by:  w5 2026-12-27 (1c214e6f8e33). Semantics: R T x w applies the first letter of w first; side clause 4's '∀ f, f v != 0 <-> f t != 0'
#      means v, t both zero or both nonzero and parallel; clause 3's p is any function V -> Z, so it says: the vectors
#      T(d,true) (R T x w), w of length <= 2, non-blank, <= 1 true and <= 1 false letter, span rank >= 2. K-clause checked over Q
#      (integrality of s, t and the factors is NOT checked: a Q-match prints 'KCLAUSE-Q-MATCH' to be checked by hand).
import sys, re, itertools
from fractions import Fraction as Fr

NAMES = {'blank': None, 'red': 0, 'blue': 1, 'green': 2}

def parse(fn):
    D = {}; side = None; x = y = None
    for l in open(fn):
        if l.startswith('side A'): side = 'A'
        elif l.startswith('side B'): side = 'B'
        m = re.match(r'\s+([AB])\((\w+),([TF])\) = (\[\[.*?\]\])', l)
        if m:
            rows = [list(map(int, r.split(','))) for r in re.findall(r'\[([-\d,]+)\]', m.group(4))]
            D[(m.group(1), NAMES[m.group(2)], m.group(3) == 'T')] = [[Fr(v) for v in r] for r in rows]
        if l.startswith('x='):
            x, y = [[Fr(int(v)) for v in s.split(',')] for s in re.findall(r'\[([-\d,]+)\]', l)]
    return D, x, y

def mv(M, z): return [sum(M[i][j] * z[j] for j in range(3)) for i in range(3)]
def det(m): return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0]) + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
def rank(vecs):
    M = [list(v) for v in vecs if any(v)]; r = 0
    if not M: return 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
def mrank(M): return rank(M)
def cols(M): return [[M[i][j] for i in range(3)] for j in range(3)]

def run(T, side, z, w):
    for (c, b) in w: z = mv(T[(side, c, b)], z)
    return z

def side_clauses(T, s, x):
    out = []
    Z = T[(s, None, False)]; U = T[(s, None, True)]
    zx, ux = mv(Z, x), mv(U, x)
    c1 = (rank([ux]) == 1) and rank([zx, ux]) > rank([zx])
    out.append((f'side {s} clause 1 (R[U]x not in span R[Z]x)', c1, f'Zx={zx} Ux={ux}'))
    out.append((f'side {s} clause 2 (rank {s}(Z) >= 2)', mrank(Z) >= 2, f'rank {mrank(Z)}'))
    nb = [(c, b) for c in range(3) for b in (False, True)]
    W = [[]] + [[e] for e in nb] + [[e, f] for e in nb for f in nb if e[1] != f[1]]
    for d in [None, 0, 1, 2]:
        vs = [mv(T[(s, d, True)], run(T, s, x, w)) for w in W]
        r = rank(vs)
        out.append((f'side {s} clause 3 d={d} (no rank<=1 reader)', r >= 2, f'rank {r}'))
    tru = [(None, True)] + [(c, True) for c in range(3)]
    confs = [([], [], [])] + [(p, q, r) for e in tru for (p, q, r) in (([e], [], []), ([], [e], []), ([], [], [e]))]
    bad = []
    for (p, q, r) in confs:
        vs = [run(T, s, x, p + [(j, b)] + q + [(i, False)] + r) for i in (0, 1) for j in (0, 1) for b in (False, True)]
        nz = [v for v in vs if any(v)]
        allpar = (len(nz) == 0) or (len(nz) == len(vs) and rank(nz) == 1)
        if allpar: bad.append((p, q, r))
    out.append((f'side {s} clause 4 (13 p/q/r configs: no common t)', not bad, f'parallel configs {bad}' if bad else '13 configs ok'))
    return out

def rank1_line(M, use_cols=True):
    """None if M = 0; else the line (as a primitive-direction vector) of its columns (use_cols) or rows, or False if rank >= 2"""
    vecs = cols(M) if use_cols else [list(r) for r in M]
    r = rank(vecs)
    if r == 0: return None
    if r >= 2: return False
    v = next(v for v in vecs if any(v)); k = next(t for t in v if t != 0)
    return tuple(t / k for t in v)

def same_line(lines):
    ls = [l for l in lines if l is not None]
    if any(l is False for l in ls): return False
    return len(set(ls)) <= 1

def kclause_side(T, s, mode):
    """Q-check: exists s0 != 0 with the K-structure on side s. mode 'A': cols of K0,K1,Z share a line, rows of K2 and Z share a line.
       mode 'B': rows of K0,K1,Z share a line (g0 = g1 used for Z)."""
    Z = T[(s, None, False)]
    # candidate scalars: eigenvalues of Z (rational roots of charpoly) - need rank(Z - s0 I) <= 1
    cands = set()
    for num in range(-60, 61):
        for den in range(1, 13):
            s0 = Fr(num, den)
            if s0 == 0: continue
            M = [[Z[i][j] - (s0 if i == j else 0) for j in range(3)] for i in range(3)]
            if mrank(M) <= 1: cands.add(s0)
    hits = []
    for s0 in cands:
        sh = lambda M: [[M[i][j] - (s0 if i == j else 0) for j in range(3)] for i in range(3)]
        MZ = sh(Z); MK = [sh(T[(s, c, False)]) for c in range(3)]
        if mode == 'A':
            okc = same_line([rank1_line(MK[0]), rank1_line(MK[1]), rank1_line(MZ)])
            okr = same_line([rank1_line(MK[2], False), rank1_line(MZ, False)]) and rank1_line(MK[2]) is not False
        else:
            okc = same_line([rank1_line(MK[0], False), rank1_line(MK[1], False), rank1_line(MZ, False)])
            okr = rank1_line(MK[2]) is not False
        if okc and okr: hits.append(s0)
    return sorted(cands), hits

def main():
    allok = True
    for fn in sys.argv[1:]:
        T, x, y = parse(fn)
        print(f'== {fn}')
        res = side_clauses(T, 'A', x) + side_clauses(T, 'B', y)
        AU, AZ = T[('A', None, True)], T[('A', None, False)]
        vis = [mv(AU, mv(T[('A', c, True)], x)) != mv(AZ, mv(T[('A', c, True)], x)) for c in range(3)]
        res.append(('A blank visible after every D c', all(vis), f'{vis}'))
        dets = {e: det(T[('A', e, True)]) for e in (None, 0, 1, 2)}
        res.append(('det A(e,true) != 0 for all e', all(v != 0 for v in dets.values()), f'{dets}'))
        BU = T[('B', None, True)]
        res.append(('det B(U) = 0', det(BU) == 0, f'det {det(BU)}'))
        res.append(('B(U) not rank <= 1', mrank(BU) >= 2, f'rank {mrank(BU)}'))
        ca, ha = kclause_side(T, 'A', 'A'); cb, hb = kclause_side(T, 'B', 'B')
        kc = not (ha and hb)
        res.append(('K-structure clause excluded (Q check)', kc, f'A scalars {ca} hits {ha}; B scalars {cb} hits {hb}' + ('' if kc else ' KCLAUSE-Q-MATCH')))
        for name, ok, why in res:
            print(f"{'OK  ' if ok else 'FAIL'} {name}: {why}")
            allok &= ok
        print(f'gauge: x1 = {x[1]}, y1 = {y[1]} (1c214e6f8e33 wants x1 = 0, y1 != 0; WLOG by GL3(Z) change of basis)')
        print('ALLHYPS', 'OK' if all(o for _, o, _ in res) else 'FAIL')

if __name__ == '__main__':
    main()

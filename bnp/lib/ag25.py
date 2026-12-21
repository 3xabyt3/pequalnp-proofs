#!/usr/bin/env python3
"""ag25: front end for the AG(2,5) rectangle-cover engine (run with python3 -I).

Blocks are maximal all-zero rectangles (P, L): P = closed point (row) set as a 25-bit mask,
L = its common zero lines (columns) as a 30-bit mask.  Cells are i*30+j.
See README.md for the instance format and piece encodings.
"""
import os, sys, struct, subprocess, time, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
ENGINE = os.path.join(HERE, 'engine')
DATA = os.path.join(HERE, 'data')

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]                       # zero lines of point i
LINE = [sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]  # points on line j
ZCOL = [F25 & ~l for l in LINE]                    # zero points of line j
ZEROS = [i * 30 + j for i in range(25) for j in range(30) if ZROW[i] >> j & 1]
assert len(ZEROS) == 600


def bits(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def mk(xs):
    return sum(1 << x for x in xs)


def cols(P):
    c = F30
    for i in bits(P):
        c &= ZROW[i]
    return c


def rows(L):
    r = F25
    for j in bits(L):
        r &= ZCOL[j]
    return r


def box(P):
    """block with point set P closed upwards: (rows(cols(P)), cols(P))"""
    L = cols(P)
    return (rows(L), L)


def is_max(b):
    P, L = b
    return P != 0 and L != 0 and cols(P) == L and rows(L) == P


def cells(b):
    P, L = b
    return {i * 30 + j for i in bits(P) for j in bits(L)}


def area(b):
    return bin(b[0]).count('1') * bin(b[1]).count('1')


A = (mk([0, 1, 5, 6, 13, 23]), mk([2, 4, 7, 8, 12, 19, 23, 24, 28]))
assert is_max(A)

_BLOCKS = None


def blocks():
    """all 360,905 maximal zero rectangles, sorted by area desc (cached in data/blocks.bin)"""
    global _BLOCKS
    if _BLOCKS is not None:
        return _BLOCKS
    fn = os.path.join(DATA, 'blocks.bin')
    if os.path.exists(fn):
        raw = open(fn, 'rb').read()
        n = struct.unpack_from('<I', raw)[0]
        v = struct.unpack_from('<%dI' % (2 * n), raw, 4)
        _BLOCKS = [(v[2 * k], v[2 * k + 1]) for k in range(n)]
        return _BLOCKS
    seen = {F25}
    st = [F25]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V)
                st.append(V)
    bl = []
    for U in seen:
        L = cols(U)
        if L and rows(L) == U:
            bl.append((U, L))
    bl.sort(key=lambda b: (-area(b), b))
    os.makedirs(DATA, exist_ok=True)
    with open(fn, 'wb') as f:
        f.write(struct.pack('<I', len(bl)))
        f.write(struct.pack('<%dI' % (2 * len(bl)), *[x for b in bl for x in b]))
    _BLOCKS = bl
    return bl


_CM = {}


def cmask(b):
    """cells of b as an int bitmask (bit i*30+j), cached"""
    m = _CM.get(b)
    if m is None:
        m = 0
        for i in bits(b[0]):
            m |= b[1] << (30 * i)
        _CM[b] = m
    return m


def pc(x):
    return bin(x).count('1')


def contains(b, c):
    return b[0] >> (c // 30) & 1 and b[1] >> (c % 30) & 1


class Instance:
    """k slots grouped in classes; each class has a count and a predicate on blocks.

    fixed:   blocks already chosen (A, B, ...): their cells are removed from the cover set and
             they count towards row/column degrees.
    cover:   cells that the chosen slots must cover (default: zero cells not covered by fixed).
    pool:    optional global predicate (e.g. avoid column j); classes refine it.
    rowmin/colmin: required TOTAL degree (fixed blocks included) per point / line.
    distinct: forbid choosing the same block twice (List.Injective / Function.Injective).
    """

    def __init__(self, fixed=(), cover=None, pool=None, distinct=False):
        self.fixed = list(fixed)
        cov = set(ZEROS)
        for b in self.fixed:
            cov -= cells(b)
        self.cover = cov if cover is None else set(cover)
        self.pool = pool
        self.classes = []   # (count, pred)
        self.rowmin = {}
        self.colmin = {}
        self.rowneed = {}   # direct extra needs for the free slots (max-ed with rowmin)
        self.colneed = {}
        self.distinct = distinct

    def add_class(self, count, pred=None):
        self.classes.append((count, pred))
        return self

    def degree(self, rmin=0, cmin=0):
        for i in range(25):
            self.rowmin[i] = rmin
        for j in range(30):
            self.colmin[j] = cmin
        return self

    def k(self):
        return sum(c for c, _ in self.classes)

    def text(self):
        out = ['# ag25 instance', 'table ' + ' '.join(map(str, M))]
        for q, (c, _) in enumerate(self.classes):
            out.append('class %d %d' % (q, c))
        for i in range(25):
            d = self.rowmin.get(i, 0) - sum(1 for b in self.fixed if b[0] >> i & 1)
            d = max(d, self.rowneed.get(i, 0))
            if d > 0:
                out.append('rowmin %d %d' % (i, d))
        for j in range(30):
            d = self.colmin.get(j, 0) - sum(1 for b in self.fixed if b[1] >> j & 1)
            d = max(d, self.colneed.get(j, 0))
            if d > 0:
                out.append('colmin %d %d' % (j, d))
        out.append('distinct %d' % int(self.distinct))
        out.append('cover %d %s' % (len(self.cover), ' '.join(map(str, sorted(self.cover)))))
        rowsout = []
        for b in blocks():
            if self.pool is not None and not self.pool(b):
                continue
            f = 0
            for q, (_, pred) in enumerate(self.classes):
                if pred is None or pred(b):
                    f |= 1 << q
            if f:
                rowsout.append('%d %d %d' % (b[0], b[1], f))
        out.append('blocks %d' % len(rowsout))
        out.extend(rowsout)
        self.npool = len(rowsout)
        return '\n'.join(out) + '\n'

    def write(self, path):
        open(path, 'w').write(self.text())
        return path

    def run(self, path, threads=10, limit=None, est=0, minjobs=0, quiet=True):
        self.write(path)
        cmd = [ENGINE, '-t', str(threads)]
        if limit:
            cmd += ['-l', str(limit)]
        if est:
            cmd += ['-e', str(est)]
        if minjobs:
            cmd += ['-j', str(minjobs)]
        cmd.append(path)
        t = time.time()
        p = subprocess.run(cmd, capture_output=True, text=True)
        res = {'time': time.time() - t, 'out': p.stdout, 'err': p.stderr[-2000:]}
        o = p.stdout
        res['status'] = ('SAT' if o.startswith('SAT') else 'UNSAT' if 'UNSAT' in o else
                         'EST' if o.startswith('EST') else 'UNKNOWN')
        res['blocks'] = [tuple(map(int, l.split()[1:])) for l in o.splitlines() if l.startswith('B ')]
        if res['status'] == 'SAT':
            check_solution(self, res['blocks'])
        return res


def check_solution(inst, sol):
    """independent re-check of a SAT answer"""
    chosen = [(p, l) for p, l, q in sol]
    for b in chosen:
        assert is_max(b), b
    cov = set()
    for b in chosen:
        cov |= cells(b)
    assert inst.cover <= cov, 'not a cover'
    allb = inst.fixed + chosen
    for i, d in inst.rowmin.items():
        assert sum(1 for b in allb if b[0] >> i & 1) >= d
    for j, d in inst.colmin.items():
        assert sum(1 for b in allb if b[1] >> j & 1) >= d
    from collections import Counter
    qc = Counter(q for _, _, q in sol)
    for q, (c, pred) in enumerate(inst.classes):
        assert qc[q] <= c
    return True


# ---------------------------------------------------------------- piece encoders
def blockB(mask):
    """B from a column mask: the closed block whose column set is `mask`"""
    return (rows(mask), mask)


MASKS8 = [2623620, 8422672, 8429700, 42469504, 134484228, 134746192, 151523456, 8917136]


def Fsize(b, B):
    return len(cells(b) - cells(A) - cells(B))


def configs_6683():
    """6683fc29ae13: B among masks <= 42469504 with |B|=10x5, j in A.2 & B.2, r containing column j
    with |F r| in {8,9,10,24,34}; then 11 blocks avoiding column j, degree >= 3 everywhere."""
    out = []
    for m in MASKS8:
        if m > 42469504:
            continue
        B = blockB(m)
        if bin(B[0]).count('1') != 10 or bin(B[1]).count('1') != 5:
            continue
        for j in bits(A[1] & B[1]):
            need = {c for c in ZEROS if c % 30 == j} - cells(A) - cells(B)   # T avoids column j
            for r in blocks():
                if r[1] >> j & 1 and need <= cells(r) and Fsize(r, B) in (8, 9, 10, 24, 34):
                    out.append((m, j, r))
    return out


def inst_6683(m, j, r):
    B = blockB(m)
    I = Instance(fixed=[A, B, r], pool=lambda b: not (b[1] >> j & 1))
    I.add_class(11)
    I.degree(3, 3)
    return I


S6 = [(2, 18), (11, 7), (12, 12), (14, 24), (17, 27), (20, 9)]


def inst_786498(big=2, extra54=True):
    """58fd08ccc977 (big=2) / 2bce9902cfc1 (big=5): B = box({1,6,18,19}); R_k (k<6) pinned through
    S6[k]; R_big has area 54, the other pinned ones area < 54 (for big=5: R_0..R_4 < 54);
    excluded row sets F and column sets G; degree >= 3; R injective.
    extra54: encode 'at least two R of area 54' as one more free slot of area 54."""
    Bp = mk([1, 6, 18, 19])
    B = box(Bp)
    assert B[0] == Bp
    Fx = {mk(s) for s in [[1], [6], [1, 16], [6, 16], [3, 13, 17, 19, 22, 24], [0, 1, 5, 6, 13, 23], [1, 6, 18, 19]]}
    Gx = {mk(s) for s in [[2], [7], [8], [23], [24]]}
    I = Instance(fixed=[A, B], pool=lambda b: b[0] not in Fx and b[1] not in Gx, distinct=True)
    for k in range(6):
        c = S6[k][0] * 30 + S6[k][1]
        if k == big:
            I.add_class(1, lambda b, c=c: contains(b, c) and area(b) == 54)
        elif k < big or big == 5:
            I.add_class(1, lambda b, c=c: contains(b, c) and area(b) < 54)
        else:
            I.add_class(1, lambda b, c=c: contains(b, c))
    if extra54:
        I.add_class(1, lambda b: area(b) == 54)
        I.add_class(5)
    else:
        I.add_class(6)
    I.degree(3, 3)
    return I


B8D = box(mk([5, 13, 17, 19]))


def configs_8d37():
    """8d37fab65a0c: u is a 6x9 block sharing no cell with A or b (58 of them)"""
    ab = cells(A) | cells(B8D)
    return [u for u in blocks() if area(u) == 54 and not (cells(u) & ab)]


def inst_uv(B, u, gv, pins=(), Fcap=None, gmin=0):
    """the 951908eebbca shape: fixed A, B, u; v with g v = gv and ten T with g <= gv, where
    g r = cells of r outside A, B, u (= gain on the residual); |F r| <= Fcap (= |F u|) if given;
    pins: cells (i,j) that some block of u::v::T must contain; degree >= 3 over A,B,U and
    >= 2 over U = u::v::T.  Dropped (relaxation): T sorted by g, multiplicity sum."""
    res = set(ZEROS) - cells(A) - cells(B) - cells(u)
    resm = sum(1 << c for c in res)
    FBm = sum(1 << c for c in set(ZEROS) - cells(A) - cells(B))
    g = lambda r: pc(cmask(r) & resm)
    cover = set(res) | {i * 30 + j for i, j in pins if not contains(u, i * 30 + j)}
    pool = (lambda r: gmin <= g(r) <= gv) if Fcap is None else (lambda r: gmin <= g(r) <= gv and pc(cmask(r) & FBm) <= Fcap)
    I = Instance(fixed=[A, B, u], cover=cover, pool=pool)
    I.add_class(1, lambda r: g(r) == gv)
    I.add_class(10)
    I.degree(3, 3)
    for i in range(25):
        I.rowneed[i] = 2 - (u[0] >> i & 1)
    for j in range(30):
        I.colneed[j] = 2 - (u[1] >> j & 1)
    return I


def inst_8d37(u):
    """8d37fab65a0c: b = box{5,13,17,19}, |F u| = 54 (u a 6x9 block off A and b), g v = 42,
    pins S6 must be covered by u, v or T."""
    return inst_uv(B8D, u, 42, pins=S6)


def configs_b747():
    """b747d93f0f75: |F u| = 49 (F = cells outside A and b), and the row condition
    510 + #(points outside A.1, b.1, u.1) <= |F u| + 11*43"""
    ab = cells(A) | cells(B8D)
    out = []
    for u in blocks():
        if len(cells(u) - ab) != 49:
            continue
        outside = 25 - bin(A[0] | B8D[0] | u[0]).count('1')
        if 510 + outside <= 49 + 11 * 43:
            out.append(u)
    return out


def inst_b747(u):
    """b747d93f0f75: as 8d37 but |F u| = 49, so also |F r| <= 49 for v and T (slack 1)"""
    # gmin 41: the other ten blocks bring <= 420 cells of the 461 (derived, sound)
    return inst_uv(B8D, u, 42, pins=S6, Fcap=49, gmin=41)


def collineations():
    """the 12,000 collineations of AG(2,5) as point permutations (point 5x+y -> (x,y)),
    with the induced line permutation; checked against LINE."""
    out = []
    ls = {LINE[j]: j for j in range(30)}
    for a, b, c, d in itertools.product(range(5), repeat=4):
        if (a * d - b * c) % 5 == 0:
            continue
        for tx, ty in itertools.product(range(5), repeat=2):
            pp = [0] * 25
            for x in range(5):
                for y in range(5):
                    pp[5 * x + y] = 5 * ((a * x + b * y + tx) % 5) + (c * x + d * y + ty) % 5
            lp = [ls[mk(pp[i] for i in bits(LINE[j]))] for j in range(30)]
            out.append((pp, lp))
    return out


def gmap(g, blk):
    pp, lp = g
    return (mk(pp[i] for i in bits(blk[0])), mk(lp[j] for j in bits(blk[1])))


def stabiliser(*bl):
    return [g for g in collineations() if all(gmap(g, b) == b for b in bl)]


def orbit_reps(items, group):
    seen, reps = set(), []
    for it in items:
        if it in seen:
            continue
        reps.append(it)
        for g in group:
            seen.add(gmap(g, it))
    return reps


def main():
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('piece', choices=['6683', '786498', '8d37', 'b747', 'blocks'])
    ap.add_argument('--threads', type=int, default=10)
    ap.add_argument('--limit', type=float, default=None)
    ap.add_argument('--est', type=int, default=0)
    ap.add_argument('--only', type=int, default=None, help='config index')
    ap.add_argument('--start', type=int, default=0, help='first config index')
    ap.add_argument('--big', type=int, default=2)
    ap.add_argument('--out', default='ag25_inst.txt')
    a = ap.parse_args()
    if a.piece == 'blocks':
        print(len(blocks()))
        return
    if a.piece == '6683':
        cf = configs_6683()
        print('configs', len(cf))
        for n, (m, j, r) in enumerate(cf):
            if a.only is not None and n != a.only:
                continue
            I = inst_6683(m, j, r)
            res = I.run(a.out, a.threads, a.limit, a.est)
            print(n, m, j, r, 'cover', len(I.cover), 'pool', I.npool, res['status'], '%.1fs' % res['time'],
                  res['out'].strip().splitlines()[-1])
            sys.stdout.flush()
    if a.piece in ('8d37', 'b747'):
        cf = configs_8d37() if a.piece == '8d37' else configs_b747()
        print('configs', len(cf))
        for n, u in enumerate(cf):
            if (a.only is not None and n != a.only) or n < a.start:
                continue
            I = inst_8d37(u) if a.piece == '8d37' else inst_b747(u)
            res = I.run(a.out, a.threads, a.limit, a.est)
            print(n, u, 'cover', len(I.cover), 'pool', I.npool, res['status'], '%.1fs' % res['time'],
                  res['out'].strip().splitlines()[-1])
            sys.stdout.flush()
    if a.piece == '786498':
        I = inst_786498(a.big)
        res = I.run(a.out, a.threads, a.limit, a.est)
        print('cover', len(I.cover), 'pool', I.npool, res['status'], '%.1fs' % res['time'], res['out'].strip())


if __name__ == '__main__':
    main()

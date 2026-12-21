#!/usr/bin/env python3
"""ag25sym: automorphisms of the AG25 25x30 table, stabilisers of pinned data, orbit reduction.

Run with python3 -I.  Convention (same as tools/ag25/ag25.py and the hub statements):
    z i j  <=>  (M[i] >> j) & 1 == 0      (point i is OFF line j: allowed / zero cell)

A table automorphism is g = (s, t): s a permutation of the 25 rows, t of the 30 columns, with
z (s i) (t j) <=> z i j for all i, j.  automorphisms() finds ALL of them by an exhaustive
backtracking search over row images (it does not assume AGL(2,5)) and checks every one.

Objects that the group acts on (all hashable):
    Rows(mask25)  Cols(mask30)  Row(i)  Col(j)  Cell(i, j)  Cells(mask750, bit 30*i+j)
    tuples (componentwise, ORDER kept), frozensets (unordered families), plain ints/str (fixed).
Weights: a frozenset of (Cell, w) pairs, or Wcells(dict) / Wrows(list) helpers below.
"""
import os, sys, json, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
NR, NC = 25, 30
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
Z = [[(M[i] >> j) & 1 == 0 for j in range(NC)] for i in range(NR)]
ZROW = [F30 & ~m for m in M]
ONCOL = [sum(1 << i for i in range(NR) if M[i] >> j & 1) for j in range(NC)]   # points ON line j
ZCOL = [F25 & ~x for x in ONCOL]


def bits(x):
    out = []
    while x:
        b = x & -x
        out.append(b.bit_length() - 1)
        x ^= b
    return out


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


def closed(P):
    return rows(cols(P)) == P


# ---------------------------------------------------------------- objects

class _T(tuple):
    __slots__ = ()
    def __repr__(self):
        return '%s%s' % (type(self).__name__, tuple.__repr__(self))


class Rows(_T):
    def __new__(cls, m): return tuple.__new__(cls, (m,))
class Cols(_T):
    def __new__(cls, m): return tuple.__new__(cls, (m,))
class Row(_T):
    def __new__(cls, i): return tuple.__new__(cls, (i,))
class Col(_T):
    def __new__(cls, j): return tuple.__new__(cls, (j,))
class Cell(_T):
    def __new__(cls, i, j): return tuple.__new__(cls, (i, j))
class Cells(_T):
    def __new__(cls, m): return tuple.__new__(cls, (m,))


def Wcells(w):
    """cell weight function {(i,j): w} (zero weights may be omitted) as an invariant object"""
    return frozenset((Cell(i, j), v) for (i, j), v in w.items() if v)


def Wrows(w):
    return frozenset((Row(i), v) for i, v in enumerate(w) if v)


def rect(P):
    """cells of the rectangle P x cols(P)"""
    c = cols(P)
    return Cells(sum(c << (30 * i) for i in bits(P)))


# ---------------------------------------------------------------- group

class G:
    """g = (s, t) with z(s i, t j) = z(i, j); inverse cached"""
    __slots__ = ('s', 't', 'si', 'ti', 'id')

    def __init__(self, s, t, idx=None):
        self.s, self.t = tuple(s), tuple(t)
        si = [0] * NR
        ti = [0] * NC
        for i, x in enumerate(s):
            si[x] = i
        for j, y in enumerate(t):
            ti[y] = j
        self.si, self.ti, self.id = tuple(si), tuple(ti), idx

    def inv(self):
        return G(self.si, self.ti)

    def __mul__(self, h):          # (g*h)(x) = g(h(x))
        return G([self.s[h.s[i]] for i in range(NR)], [self.t[h.t[j]] for j in range(NC)])

    def is_id(self):
        return self.s == tuple(range(NR)) and self.t == tuple(range(NC))

    def key(self):
        return self.s + self.t


def is_aut(s, t):
    return all(Z[s[i]][t[j]] == Z[i][j] for i in range(NR) for j in range(NC))


def automorphisms(cache=True):
    """all (s, t) table automorphisms, exhaustive; cached in data/aut.json"""
    fn = os.path.join(DATA, 'aut.json')
    if cache and os.path.exists(fn):
        raw = json.load(open(fn))
        return [G(s, t, k) for k, (s, t) in enumerate(raw)]
    lines = {ONCOL[j]: j for j in range(NC)}
    # columns are distinct as row sets, so t is determined by s.  Search over s; partial line
    # map lmap (source line -> image line) is fixed as soon as two points of a line are placed
    # (checked below: any two points lie on exactly one common line of this table, so the
    # image line is determined); every assignment must keep incidence AND non-incidence with
    # every mapped line, and lmap must stay injective.  The leaves are re-checked by is_aut.
    through = [[j for j in range(NC) if ONCOL[j] >> i & 1] for i in range(NR)]
    common = {}
    for a in range(NR):
        for b in range(NR):
            if a != b:
                cl = [j for j in range(NC) if ONCOL[j] >> a & 1 and ONCOL[j] >> b & 1]
                assert len(cl) == 1
                common[a, b] = cl[0]
    out = []
    s = [-1] * NR
    used = [False] * NR
    lmap = [-1] * NC
    limg = [False] * NC

    def rec(k):
        if k == NR:
            t = [lines.get(mk(s[i] for i in bits(ONCOL[j])), -1) for j in range(NC)]
            if -1 not in t and is_aut(s, t):
                out.append((list(s), t))
            return
        for x in range(NR):
            if used[x]:
                continue
            ok = True
            for j in range(NC):            # incidence with already mapped lines
                if lmap[j] >= 0 and ((ONCOL[j] >> k & 1) != (ONCOL[lmap[j]] >> x & 1)):
                    ok = False
                    break
            if not ok:
                continue
            newl = []
            for j in through[k]:
                if lmap[j] >= 0:
                    continue
                pa = [i for i in bits(ONCOL[j]) if i < k]
                if pa:
                    jj = common[s[pa[0]], x]
                    if limg[jj] or any(not (ONCOL[jj] >> s[i] & 1) for i in pa):
                        ok = False
                        break
                    # assigned points off j must not land on jj
                    if any(ONCOL[jj] >> s[i] & 1 for i in range(k) if not (ONCOL[j] >> i & 1)):
                        ok = False
                        break
                    lmap[j] = jj
                    limg[jj] = True
                    newl.append(j)
            if ok:
                s[k] = x
                used[x] = True
                rec(k + 1)
                used[x] = False
                s[k] = -1
            for j in newl:
                limg[lmap[j]] = False
                lmap[j] = -1

    rec(0)
    os.makedirs(DATA, exist_ok=True)
    json.dump(out, open(fn, 'w'))
    return [G(s_, t_, k) for k, (s_, t_) in enumerate(out)]


def act(g, o):
    """image of object o under g"""
    if isinstance(o, Rows):
        return Rows(mk(g.s[i] for i in bits(o[0])))
    if isinstance(o, Cols):
        return Cols(mk(g.t[j] for j in bits(o[0])))
    if isinstance(o, Row):
        return Row(g.s[o[0]])
    if isinstance(o, Col):
        return Col(g.t[o[0]])
    if isinstance(o, Cell):
        return Cell(g.s[o[0]], g.t[o[1]])
    if isinstance(o, Cells):
        m = o[0]
        r = 0
        for c in bits(m):
            r |= 1 << (30 * g.s[c // 30] + g.t[c % 30])
        return Cells(r)
    if isinstance(o, frozenset):
        return frozenset(act(g, x) for x in o)
    if isinstance(o, tuple):
        return tuple(act(g, x) for x in o)
    if isinstance(o, list):
        return [act(g, x) for x in o]
    return o          # scalars are fixed


def stabiliser(fixed, group=None):
    """elements of group (default: all automorphisms) fixing every object in `fixed`"""
    if group is None:
        group = automorphisms()
    return [g for g in group if all(act(g, o) == o for o in fixed)]


def closure_check(H):
    """H is a group: contains id, closed under products (checked on all pairs if small)"""
    keys = {g.key() for g in H}
    if tuple(range(NR)) + tuple(range(NC)) not in keys:
        return False
    if len(H) <= 400:
        return all((a * b).key() in keys for a in H for b in H)
    return all((a * b).key() in keys for a in H[:20] for b in H)


def orbit_reduce(cases, H):
    """cases: list of objects.  Returns (reps, assign) where reps = list of case indices chosen as
    representatives (first case of each orbit in list order) and assign[k] = (r, g) with
    act(g, cases[k]) == cases[reps[r]] (g = identity for reps)."""
    pos = {}
    for k, c in enumerate(cases):
        pos.setdefault(c, k)
    assign = [None] * len(cases)
    reps = []
    for k, c in enumerate(cases):
        if assign[k] is not None:
            continue
        if pos[c] != k:            # duplicate entry in the list
            assign[k] = assign[pos[c]]
            continue
        r = len(reps)
        reps.append(k)
        for g in H:
            d = act(g, c)          # g maps rep c to d, so g^-1 maps d to c
            kd = pos.get(d)
            if kd is not None and assign[kd] is None:
                assign[kd] = (r, g.inv() if not g.is_id() else g)
        for k2, c2 in enumerate(cases):   # duplicates of orbit members
            if assign[k2] is None and pos[c2] != k2 and assign[pos[c2]] is not None:
                assign[k2] = assign[pos[c2]]
    for k, (r, g) in enumerate(assign):
        assert act(g, cases[k]) == cases[reps[r]], k
    return reps, assign


def orbit_count(cases, H):
    """number of H-orbits meeting the case list (fast count, no maps)"""
    seen, n = set(), 0
    S = set(cases)
    for c in cases:
        if c in seen:
            continue
        n += 1
        for g in H:
            d = act(g, c)
            if d in S:
                seen.add(d)
    return n


def group_facts():
    A = automorphisms()
    pt = [g for g in A if g.s[0] == 0 and g.s[1] == 1]
    return {'order': len(A), 'all_checked': all(is_aut(g.s, g.t) for g in A),
            'is_group': closure_check(A), 'fix_0_1': len(pt),
            'point_transitive': len({g.s[0] for g in A}) == 25,
            'line_transitive': len({g.t[0] for g in A}) == 30}


if __name__ == '__main__':
    print(group_facts())

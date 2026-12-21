#!/usr/bin/env python3
"""Orbit counts for the AG25 units of the 2026-12-17 measurement (python3 -I units.py [name]).

For every unit two stabilisers are reported:
  strict  = preserve ALL data named in the statement (pins on the case variable included);
  relaxed = preserve only the data the per-case OBLIGATION mentions (the conclusion / the parts of
            the hypotheses that do not restrict the case variable).  Pins that only restrict the
            case variable (e.g. '0 ∉ R 0', '4 ∈ A', 'hot t', 'rep t') select which cases exist; they
            are dropped from the obligation, which is then stated for the representative without
            them (equivalent: Q(rep) <-> Q(case) for g in the relaxed stabiliser).
"""
import os, sys, json
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ag25sym import *

SCR = os.environ.get('SCRATCH', 'scratch')


def report(name, cases, presets):
    out = {'unit': name, 'cases': len(cases)}
    for label, fixed in presets:
        H = stabiliser(fixed)
        n = orbit_count(cases, H)
        out[label] = {'stab': len(H), 'orbits': n, 'factor': round(len(cases) / n, 2)}
    print(json.dumps(out))
    sys.stdout.flush()
    return out


def closed_sets():
    """all closed row sets (rows(cols P) == P) with nonempty cols, as masks"""
    seen, st = {F25}, [F25]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V)
                st.append(V)
    return [U for U in seen if cols(U) and rows(cols(U)) == U]


# ------------------------------------------------------------ ddbae96fc841
def cases_ddbae():
    R0 = [P for P in closed_sets() if bin(P).count('1') == 3 and bin(cols(P)).count('1') == 15
          and P & 2 and not P & 1]
    pairs = []
    for P in R0:
        for p in range(25):
            if P >> p & 1 or not closed(1 << p):
                continue
            cnt = [bin(P & ONCOL[j]).count('1') for j in range(30) if ONCOL[j] >> p & 1]
            if max(cnt) == 2:
                pairs.append((Rows(P), Row(p)))
    return [Rows(P) for P in R0], pairs


def ddbae():
    R0, pairs = cases_ddbae()
    report('ddbae96fc841 R0', R0, [('strict', [Row(0), Row(1)]), ('relaxed', [])])
    report('ddbae96fc841 (R0,p)', pairs, [('strict', [Row(0), Row(1)]), ('relaxed', [])])


# ------------------------------------------------------------ 9dbf4e7b560d
def good0(U):
    """closed off row 0: U = {i != 0 : cols U ⊆ zrow i}"""
    c = cols(U)
    return U and c and not U & 1 and (rows(c) & ~1) == U


def cases_9dbf():
    out = set()
    for P in closed_sets():
        U = P & ~1
        if not U:
            continue
        c = cols(U)
        V = rows(c) & ~1
        if good0(V) and not V >> 3 & 1 and bin(V).count('1') * bin(c).count('1') >= 54:
            out.add(V)
    return [Rows(V) for V in sorted(out)]


def S(n):
    return n & F25


def hitcells(P):
    return rect(P)[0]


def ddbf_fixed():
    U0 = hitcells(mk([0, 1, 5, 6, 13, 23])) | hitcells(S(295561)) | hitcells(S(16845829))
    return [Row(0), Cells(U0)]


def dbf():
    cs = cases_9dbf()
    ref = json.load(open(SCR + '/w5/p9dbf/rcases.json'))
    assert {mk(r) for r, _ in ref} == {c[0] for c in cs}, 'census mismatch'
    fx = ddbf_fixed()
    report('9dbf4e7b560d r', cs, [('strict', fx + [Row(3)]), ('relaxed', fx)])


# ------------------------------------------------------------ e70e27069809
REQ_E70E = [744974922, 743892521, 1035857787, 354982048, 1022868975, 710265962, 708030025, 997718971, 313274656,
            1005514479, 934803198, 931098109, 922673115, 543229472, 937163631, 796835710, 788396797, 803993083, 0,
            801071023, 519827390, 535289725, 534724347, 137511008, 528349135]


def e70e_fixed():
    E = sum(REQ_E70E[i] << (30 * i) for i in range(25))
    return [Cells(E), Cell(4, 2)]


def e70e_cases():
    return [Rows(mk(a)) for a in json.load(open(SCR + '/w5/pe70e/cases.json'))]


def e70e():
    cs = e70e_cases()
    fx = e70e_fixed()
    strict = fx + [Row(4), Row(0), Row(2), Row(3), Row(7), Row(9),
                   Rows(mk([2, 4, 7, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24]))]
    report('e70e27069809 A', cs, [('strict', strict), ('relaxed', fx)])


# ------------------------------------------------------------ 6f70349eda58
def E_6f70():
    T = mk([2, 4, 7, 8, 12, 19, 23, 24, 28])
    A = rows(T)
    h1, h2 = rect(mk([2, 9, 18]))[0], rect(mk([11, 18]))[0]
    E = 0
    for i in range(25):
        for j in range(30):
            c = 30 * i + j
            if Z[i][j] and not (A >> i & 1 and T >> j & 1) and not h1 >> c & 1 and not h2 >> c & 1:
                E |= 1 << c
    return E


def f6f70():
    cs = [Rows(mk(t)) for t in json.load(open(SCR + '/w5/p6f70/cases.json'))]
    fx = [Row(18), Cells(E_6f70())]
    report('6f70349eda58 t', cs, [('strict', fx + [Row(i) for i in range(5)]), ('relaxed', fx)])


# ------------------------------------------------------------ efec7888637d
def efec_cases():
    src = open(SCR + '/w6/sf6bf/chk2.py').read().split("print('triples'")[0]
    ns = {}
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        exec(src, ns)
    eq = [r for r in ns['low'] if r[0] == 424]
    unord = {(frozenset([Rows(mk(r[1])), Rows(mk(r[2]))]), Rows(mk(r[3]))) for r in eq}
    return sorted(unord, key=repr), len(eq)


def efec():
    cs, nord = efec_cases()
    A = Rows(mk([0, 1, 5, 6, 13, 23]))
    fx = [Row(0), A]
    report('efec7888637d ({Ri,Rk},Rl) [%d ordered]' % nord, cs,
           [('strict', fx + [Row(1), Row(2), Row(3), Row(5)]), ('relaxed', fx)])


# ------------------------------------------------------------ b52a2dce68bf
def maxrects():
    return [(P, cols(P)) for P in closed_sets()]


def b52a_fixed(x):
    a = rect(mk([0, 1, 5, 6, 13, 23]))[0]
    bB = rect(rows(cols(mk([10, x]))))[0] if False else 0
    # box B = (B, cols B) with B = {10,x} as a set (not closed): cells B x cols(B)
    Bm, Cm = mk([10, x]), mk([3, 10])
    bB = sum(cols(Bm) << (30 * i) for i in bits(Bm))
    bC = sum(cols(Cm) << (30 * i) for i in bits(Cm))
    return [Row(10), Cells(a | bB | bC)]


def b52a():
    BC = [(Rows(mk([10, x])), Rows(mk([3, 10]))) for x in (9, 16, 22)]
    report('b52a2dce68bf (B,C)', BC, [('strict', [Row(10), rect(mk([0, 1, 5, 6, 13, 23])), Row(3), Col(8)]),
                                      ('relaxed', [Row(10), rect(mk([0, 1, 5, 6, 13, 23]))])])
    br = [Cells(rect(P)[0]) for P, L in maxrects() if not P >> 10 & 1 and P & 1 and L >> 6 & 1]
    for x in (16, 9, 22):
        fx = b52a_fixed(x)
        report('b52a2dce68bf x=%d branches at (0,6)' % x, br, [('strict', fx + [Cell(0, 6)]), ('relaxed', fx)])


UNITS = {'ddbae': ddbae, '9dbf': dbf, 'e70e': e70e, '6f70': f6f70, 'efec': efec, 'b52a': b52a}

if __name__ == '__main__':
    for k in (sys.argv[1:] or UNITS):
        UNITS[k]()

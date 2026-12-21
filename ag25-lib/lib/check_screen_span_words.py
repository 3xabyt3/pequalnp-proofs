#!/usr/bin/env python3
# tool: exact span-condition checker for 3-wide forward/forward screen layouts with the 'O w = a_w b_w^T, clean c w ->
#       m*O w not in span{O t : legal t, not clean c}' condition: given the 8 letter matrices of each side (+ x, y) it lists,
#       per colour, the clean legal words whose O lies in the span of the non-clean ones (mod a prime, or exact over Q).
#       Legal word filters: 'l2b3' = <= 1 blank and (|w| <= 2 or |w| = 3 with a blank at position 3) (af881a57d1cd),
#       'all3' = <= 1 blank, |w| <= 3. Letter index: 0 (blank,f) 1 (blank,t) 2+2c (c,f) 3+2c (c,t). run = foldl (first
#       letter applied first) on both sides unless --revB.
# in: as a module: check(MA, MB, x, y, legal='l2b3', p=None|prime) -> {c: [failing clean words]}; words(legal) list.
#     CLI: JSON file {"A": 8x3x3, "B": 8x3x3, "x": [..], "y": [..]} [--legal l2b3] [--p 2147483647] (default exact Q).
# out: per colour: number of clean words, rank of the non-clean span, failing clean words (letter tuples).
# by: w2 2026-12-21 (af881a57d1cd, layout 75 piece)
import argparse, itertools, json, sys
from fractions import Fraction

LETTERS = [(None, False), (None, True)] + [(c, b) for c in range(3) for b in (False, True)]


def words(legal='l2b3', maxl=3):
    out = []
    for L in range(maxl + 1):
        for w in itertools.product(range(8), repeat=L):
            nb = sum(1 for e in w if LETTERS[e][0] is None)
            if nb > 1:
                continue
            if legal == 'l2b3' and L == 3 and LETTERS[w[2]][0] is not None:
                continue
            out.append(w)
    return out


def clean(c, w):
    return all(LETTERS[e][1] or LETTERS[e][0] == c for e in w)


def _mv(M, t, p):
    r = [sum(M[i][j] * t[j] for j in range(3)) for i in range(3)]
    return [v % p for v in r] if p else r


def run(M, x, w, p=None):
    t = list(x)
    for e in w:
        t = _mv(M[e], t, p)
    return t


class Basis:
    """incremental row-echelon basis over GF(p) or Q"""
    def __init__(self, p):
        self.p = p; self.rows = {}  # pivot col -> row

    def reduce(self, v):
        p = self.p
        v = [(a % p) if p else Fraction(a) for a in v]
        for piv in sorted(self.rows):
            if v[piv]:
                r = self.rows[piv]; f = v[piv]
                v = [((a - f * b) % p) if p else (a - f * b) for a, b in zip(v, r)]
        return v

    def add(self, v):
        v = self.reduce(v)
        for k, a in enumerate(v):
            if a:
                inv = pow(int(a), p - 2, self.p) if (p := self.p) else 1 / a
                v = [((b * inv) % p) if p else b * inv for b in v]
                # keep fully reduced: eliminate k from other rows
                for q in list(self.rows):
                    r = self.rows[q]
                    if r[k]:
                        f = r[k]
                        self.rows[q] = [((b - f * c) % p) if p else (b - f * c) for b, c in zip(r, v)]
                self.rows[k] = v
                return True
        return False

    def contains(self, v):
        return not any(self.reduce(v))


def check(MA, MB, x, y, legal='l2b3', p=None, revB=False, maxl=3):
    W = words(legal, maxl)
    O = {}
    for w in W:
        a = run(MA, x, w, p)
        b = run(MB, y, (w[::-1] if revB else w), p)
        O[w] = [a[i] * b[j] for i in range(3) for j in range(3)]
    res = {}
    for c in range(3):
        B = Basis(p)
        for w in W:
            if not clean(c, w):
                B.add(O[w])
        cl = [w for w in W if clean(c, w)]
        fail = [w for w in cl if B.contains(O[w])]
        res[c] = {'nclean': len(cl), 'rank': len(B.rows), 'fail': fail}
    return res


def wname(w):
    s = []
    for e in w:
        c, b = LETTERS[e]
        s.append(('_' if c is None else str(c)) + ('t' if b else 'f'))
    return '.'.join(s) if s else 'eps'


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('file'); ap.add_argument('--legal', default='l2b3'); ap.add_argument('--p', type=int, default=0)
    ap.add_argument('--revB', action='store_true')
    a = ap.parse_args()
    d = json.load(open(a.file))
    conv = (lambda v: v) if a.p else (lambda v: Fraction(v) if not isinstance(v, str) else Fraction(v))
    MA = [[[conv(v) for v in row] for row in M] for M in d['A']]
    MB = [[[conv(v) for v in row] for row in M] for M in d['B']]
    r = check(MA, MB, [conv(v) for v in d['x']], [conv(v) for v in d['y']], a.legal, a.p or None, a.revB)
    for c in range(3):
        print(f"colour {c}: clean {r[c]['nclean']} rank(non-clean) {r[c]['rank']} fail {len(r[c]['fail'])}:",
              ' '.join(wname(w) for w in r[c]['fail'][:40]))

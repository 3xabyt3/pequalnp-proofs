# w5 1c21: exact per-colour wrong-tensor span at a layout-101 dump point (fc_<tag>.out): for L<=maxl, rank of {a(w) (x) b(w) : w wrong for c},
# number of clean words whose tensor lies in that span (=> no C_c at these letters), and a 'dead' verdict. Reuses check_layout101_sideform_hyps.parse.
import sys, itertools
sys.path.insert(0, '.'); from check_layout101_sideform_hyps import parse, mv, rank
from fractions import Fraction as Fr
LET = [(None, False), (None, True)] + [(c, b) for c in range(3) for b in (False, True)]
NM = {(None, False): 'Z', (None, True): 'U'}
for c in range(3): NM[(c, False)] = f'K{c}'; NM[(c, True)] = f'D{c}'
def words(maxl):
    for L in range(maxl + 1):
        for w in itertools.product(LET, repeat=L):
            if sum(e[0] is None for e in w) <= 1: yield list(w)
def ok(w, c): return all(e[1] or e[0] == c for e in w)
def tens(T, x, y, w):
    a = x
    for e in w: a = mv(T[('A',) + e], a)
    b = y
    for e in reversed(w): b = mv(T[('B',) + e], b)
    return [ai * bj for ai in a for bj in b]
def inspan(basis_rank, basis, v): return rank(basis + [v]) == basis_rank

fn, maxl = sys.argv[1], int(sys.argv[2])
T, x, y = parse(fn)
W = list(words(maxl))
for c in range(3):
    wrong = [tens(T, x, y, w) for w in W if not ok(w, c)]
    r = rank(wrong)
    # reduced basis for membership
    clean_in = [w for w in W if ok(w, c) and rank(wrong + [tens(T, x, y, w)]) == r]
    print(f'colour {c}: wrong words {len(wrong)}, span rank {r}/9, clean tensors inside span: {len(clean_in)}',
          ' '.join('['+','.join(NM[e] for e in w)+']' for w in clean_in[:8]))

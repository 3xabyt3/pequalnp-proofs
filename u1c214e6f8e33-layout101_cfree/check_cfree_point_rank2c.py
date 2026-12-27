# w5 1c21: exact follow-up of a C-free hit (cf_*.json vec): per colour exact null space of the wrong tensors (Fractions, L<=3),
# clean tensors outside the span, then random integer members of the null space: rank <= 2 and nonzero on every clean tensor?
# also prints a verbose-dump-like text so check_layout101_sideform_hyps.py can check clause 4 / K-clause.
import sys, json, random, itertools
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, '.')
from search_layout101_cfree_letters import letters, Model, LET
v = np.array(json.load(open(sys.argv[1]))['vec'], dtype=np.int64)
MA = letters(v, 0, [1, 1, 0]); MB = letters(v, 36, [0, 0, 1]); x = v[72:75]; y = v[75:78]
m = Model([1, 1, 0], [0, 0, 1], 3, True)
As, Bs = m.runs(MA, MB, x, y)
T = [[Fr(int(a)) * Fr(int(b)) for a in As[i] for b in Bs[i]] for i in range(len(As))]
def nullspace(rows):
    M = [r[:] for r in rows]; piv = []; r = 0
    for c in range(9):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; inv = 1 / M[r][c]; M[r] = [t * inv for t in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0: f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(9) if c not in piv]; basis = []
    for f in free:
        z = [Fr(0)] * 9; z[f] = Fr(1)
        for i, pc in enumerate(piv): z[pc] = -M[i][f]
        basis.append(z)
    return basis
def det(m): return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0]) + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))
allok = True
for c in range(3):
    wr = [T[i] for i in range(len(T)) if not m.okm[i, c]]; cl = [T[i] for i in range(len(T)) if m.okm[i, c]]
    B = nullspace(wr); good = None
    for trial in range(600):
        k = [random.randint(-4, 4) for _ in range(3)]
        if not any(k): continue
        side = trial % 2
        # linear conditions C k = 0 (side 0) or k^T C = 0 (side 1) on the null-space coordinates
        rows = []
        for i in range(3):
            rows.append([sum((Bv[3*i+j] if side == 0 else Bv[3*j+i]) * k[j] for j in range(3)) for Bv in B])
        sub = nullspace([r + [Fr(0)] * (9 - len(r)) for r in rows]) if len(B) <= 9 else []
        sub = [z[:len(B)] for z in sub if any(z[:len(B)])]
        if not sub: continue
        co = [sum(random.randint(-5, 5) * z[i] for z in sub) for i in range(len(B))]
        C = [sum(co[t] * B[t][j] for t in range(len(B))) for j in range(9)]
        if not any(C): continue
        if all(sum(a * b for a, b in zip(C, t)) != 0 for t in cl): good = [C[0:3], C[3:6], C[6:9]]; break
    print(f'colour {c}: null dim {len(B)}, rank<=2 member nonzero on all {len(cl)} clean: {"FOUND " + str([[str(t) for t in r] for r in good]) if good else "none in 400 tries"}')
    allok &= good is not None
print('CFREE-FOLLOWUP', 'WITNESS-CANDIDATE (check clause 4 + K-clause next)' if allok else 'no')

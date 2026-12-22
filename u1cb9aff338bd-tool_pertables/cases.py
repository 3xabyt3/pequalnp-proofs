# 1cb9aff338bd: enumerate the (A, B) cases of the statement (5-row closed A, B, H rule, (x,y,m) list, 25 <= n <= 27)
import sys, itertools, json; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25
M = ag25.M; z = lambda i, j: not (M[i] >> j & 1)
c = lambda A: sum(1 << j for j in range(30) if all(z(i, j) for i in ag25.bits(A)))
r = lambda W: sum(1 << i for i in range(25) if all(z(i, j) for j in ag25.bits(W)))
pc = lambda m: bin(m).count('1')
TR = {(7,10,7),(8,9,7),(8,10,7),(9,8,7),(9,9,6),(9,10,6),(10,7,7),(10,8,7),(10,9,6),(10,10,6),(10,10,7)}
As = []
for t in itertools.combinations([i for i in range(25) if i not in (8, 20)], 3):
    A = (1 << 8) | (1 << 20) | sum(1 << i for i in t); P = c(A)
    if P >> 9 & 1 and P >> 2 & 1 and r(P) == A: As.append(A)
Bs = []
for t in itertools.combinations([i for i in range(25) if i != 8], 4):
    B = (1 << 8) | sum(1 << i for i in t); Q = c(B)
    if Q >> 12 & 1 and r(Q) == B: Bs.append(B)
z8 = sum(1 << j for j in range(30) if z(8, j))
cases = []
for A in As:
    P = c(A)
    for B in Bs:
        if A & B != 1 << 8: continue
        Q = c(B); S = z8 & ~P & ~Q
        H = sum(1 << i for i in range(25) if all(z(i, j) for j in ag25.bits(S)))
        if pc(H) != 5 or H & A & ~(1 << 8) or H & B & ~(1 << 8): continue
        if (pc(P), pc(Q), pc(S)) not in TR: continue
        n = pc(P) + pc(Q) + pc(c(H))
        if not 25 <= n <= 27: continue
        cases.append((A, B, H))
print('As', len(As), 'Bs', len(Bs), 'cases', len(cases))
json.dump(cases, open('cases.json', 'w'))
for A, B, H in cases[:10]: print(ag25.bits(A), ag25.bits(B), ag25.bits(H), pc(c(A)), pc(c(B)))

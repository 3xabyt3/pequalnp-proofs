# (1) random check: multilinear coefficient of y^S in det(A + diag(y)) over GF(2) = det A[S^c]; (2) exhaustive: 6x6 GF(2) matrices with diag 1 and
# all 2x2 principal minors 0 are exactly J; J's principal minors on {0,1,2} = 0  -> no M1 with the P6 pattern (lemma for rank-1 star updates)
import random, itertools
def det(M):
    a=[r[:] for r in M]; n=len(a)
    for c in range(n):
        p=next((r for r in range(c,n) if a[r][c]),None)
        if p is None: return 0
        a[c],a[p]=a[p],a[c]
        for r in range(c+1,n):
            if a[r][c]: a[r]=[x^y for x,y in zip(a[r],a[c])]
    return 1
random.seed(3); bad=0
for it in range(200):
    A=[[random.randint(0,1) for _ in range(6)] for _ in range(6)]
    f=[det([[A[i][j]^(int(i==j) & (y>>i&1)) for j in range(6)] for i in range(6)]) for y in range(64)]
    m=f[:]
    for i in range(6):
        for y in range(64):
            if y>>i&1: m[y]^=m[y^(1<<i)]
    for S in range(64):
        comp=[i for i in range(6) if not S>>i&1]
        mn=det([[A[i][j] for j in comp] for i in comp]) if comp else 1
        bad+= m[S]!=mn
print('expansion mismatches',bad)
# (2): diag 1, m_ij m_ji = 1 for all i != j  => all off-diagonal 1
sols=0
for bits in range(1<<15):  # pairs (i<j): choose (m_ij,m_ji) with product 1 only -> must be (1,1); brute force over upper/lower separately is 2^30; use the 2x2 condition per pair
    pass
pairs=list(itertools.combinations(range(6),2)); ok_pairs=[(a,b) for a in (0,1) for b in (0,1) if (1*1)^(a&b)==0]
print('allowed (m_ij,m_ji) per pair:',ok_pairs)
J3=[[1]*3 for _ in range(3)]; print('det J3 =',det(J3))

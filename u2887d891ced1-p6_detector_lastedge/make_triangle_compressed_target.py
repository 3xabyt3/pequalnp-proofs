# D_T(G) = sum over S subset of T of col(G + S), T = rank-1 triangle; G over the 7 edges off T (order Ep); writes 128-char target
import itertools, sys
E=[(i,j) for i in range(5) for j in range(i+1,5)]
cols=list(itertools.product(range(3),repeat=5))
def col(S): return any(all(c[E[e][0]]!=c[E[e][1]] for e in S) for c in cols)
T=[int(x) for x in sys.argv[1].split(',')]; Ep=[e for e in range(10) if e not in T]
t=[]
for G in range(1<<len(Ep)):
    S=[Ep[i] for i in range(len(Ep)) if G>>i&1]; v=0
    for r in range(len(T)+1):
        for Q in itertools.combinations(T,r): v^=col(S+list(Q))
    t.append(int(v))
open(sys.argv[2],'w').write(''.join(map(str,t)))
print('Ep',[E[e] for e in Ep],'ones',sum(t),'t(empty)',t[0],'t(all)',t[-1])
# Mobius check
m=t[:]
for i in range(len(Ep)):
    for G in range(1<<len(Ep)):
        if G>>i&1: m[G]^=m[G^(1<<i)]
print('monomials',[[E[Ep[i]] for i in range(len(Ep)) if G>>i&1] for G in range(1<<len(Ep)) if m[G]])

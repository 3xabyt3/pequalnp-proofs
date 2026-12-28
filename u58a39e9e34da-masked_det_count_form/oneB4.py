# w2 58a39e9e34da: is sgn on S_n a function of |sigma cap B| for one cell set B? (=> <= n+1 two-valued product terms by interpolation)
import itertools, numpy as np, sys
n=int(sys.argv[1]); P=list(itertools.permutations(range(n)))
SG=np.array([(-1)**sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j]) for p in P])
bits=np.array([[p[i]*n+i for i in range(n)] for p in P])
N=1<<(n*n); good=0; ex=[]
for m0 in range(0,N,1<<16):
    m=np.arange(m0,min(N,m0+(1<<16)),dtype=np.int64)
    K=np.zeros((len(m),len(P)),dtype=np.int64)
    for i in range(n): K+=(m[:,None]>>bits[None,:,i])&1
    # pure iff for each level, all signs equal: compare min/max of sign per level
    ok=np.ones(len(m),bool)
    for lev in range(n+1):
        msk=(K==lev)
        hasp=(msk&(SG[None,:]==1)).any(1); hasn=(msk&(SG[None,:]==-1)).any(1)
        ok&=~(hasp&hasn)
    good+=ok.sum()
    if ok.any() and len(ex)<3: ex+= [int(x) for x in m[ok][:3]]
print('n',n,'pure masks',good,'examples',ex)

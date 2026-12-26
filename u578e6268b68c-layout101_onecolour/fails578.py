import re,sys,itertools,sympy as sp
pA=[1,1,0]; pB=[0,0,1]
def side(p,prm):
    N=sp.Matrix(3,3,prm[0:9]); u=sp.Matrix(prm[9:12]); v=sp.Matrix(prm[12:15]); L={('N',0):N,('N',1):N+u*v.T}
    for c in range(3):
        q=prm[15+14*c:29+14*c]; a=sp.Matrix(q[0:3]); b=sp.Matrix(q[6:9]); h=q[12]
        K=N+a*b.T; L[(c,0)]=K
        L[(c,1)]=K+(u if p[c] else u+h*a)*((v+h*b) if p[c] else v).T
    return L,u,v
fn=sys.argv[1]; c=int(sys.argv[2])
t=open(fn).read(); P=list(map(int,re.findall(r'^PARAMS (.*)$',t,re.M)[-1].split()))
A,u,v=side(pA,P[0:57]); B,u2,v2=side(pB,P[57:114]); x=sp.Matrix(P[114:117]); y=sp.Matrix(P[117:120]); PQ=P[120:156]
Pm=[sp.Matrix(PQ[6*c+3*k:6*c+3*k+3]) for k in range(2)]; Qm=[sp.Matrix(PQ[18+6*c+3*k:18+6*c+3*k+3]) for k in range(2)]
C=sum((Pm[k]*Qm[k].T for k in range(2)),sp.zeros(3,3))
letters=[('N',0),('N',1)]+[(cc,b) for cc in range(3) for b in (0,1)]
nm={('N',0):'N-',('N',1):'N+'}
for cc in range(3): nm[(cc,0)]='K%d'%cc; nm[(cc,1)]='D%d'%cc
fails=[]
for L in range(0,4):
    for w in itertools.product(letters,repeat=L):
        if sum(1 for e in w if e[0]=='N')>1: continue
        a=x
        for e in w: a=A[e]*a
        bb=y
        for e in reversed(w): bb=B[e]*bb
        z=(a.T*C*bb)[0]
        clean=all(e[1]==1 or e[0]==c for e in w)
        if (z!=0)!=clean: fails.append((' '.join(nm[e] for e in w),'clean' if clean else 'wrong',z))
print(fn,'colour',c,'fails',len(fails))
from collections import Counter
print('wrong fails with K1:',sum(1 for f in fails if 'K1' in f[0] and f[1]=='wrong'),' clean fails:',sum(1 for f in fails if f[1]=='clean'))
for f in fails[:25]: print(' ',f)

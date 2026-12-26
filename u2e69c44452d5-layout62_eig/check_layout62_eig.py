# exact check of a lr3g PARAMS point against every hypothesis of a6f2583f8f94 (layout 62, all heights != 0)
import sys, itertools, numpy as np
from fractions import Fraction
P=[int(t) for t in open(sys.argv[1]).read().split('PARAMS')[-1].split()[:147]]
MAXL=int(sys.argv[2]) if len(sys.argv)>2 else 3
def side(p, r, pp):
    N=np.array(p[0:9],dtype=object).reshape(3,3); u=np.array(p[9:12],dtype=object); v=np.array(p[12:15],dtype=object)
    M=[None]*8; M[0]=N; M[1]=N+np.outer(u,v)
    for c in range(3):
        q=p[15+14*c:29+14*c]; F=N.copy(); U=u.copy(); W=v.copy()
        for k in range(2):
            a=np.array(q[3*k:3*k+3],dtype=object); b=np.array(q[6+3*k:9+3*k],dtype=object); h=q[12+k]
            if k<r[c]: F=F+np.outer(a,b)
            if pp[c]<=k<r[c]: U=U+h*a
            if k<pp[c]: W=W+h*b
        M[2+2*c]=F; M[3+2*c]=F+np.outer(U,W)
    return M
MA=side(P[0:57],[2,1,1],[2,0,0]); MB=side(P[57:114],[0,1,1],[0,0,0])
x=np.array(P[114:117],dtype=object); y=np.array(P[117:120],dtype=object)
C=[np.array(P[120+9*c:129+9*c],dtype=object).reshape(3,3) for c in range(3)]
det=lambda a,b,c: a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def run(M,v,w):
    for e in w: v=M[e].dot(v)
    return v
l=[MA[2+2*i].dot(x) for i in range(3)]; r=[MB[2+2*i].dot(y) for i in range(3)]
N=MB[0]
par=lambda s,t: all(s[a]*t[b]==s[b]*t[a] for a in range(3) for b in range(3))
H={'gauge':(x[0]==0 and x[1]==0 and x[2]!=0 and y[2]==0),
   'AT!=A0 on x': any(run(MA,x,[1])!=run(MA,x,[0])), 'A0x=0': all(run(MA,x,[0])==0),
   'det l!=0': det(*l)!=0, 'det r=0': det(*r)==0, 'distinct r': all(not par(r[i],r[j]) for i in range(3) for j in range(i+1,3)),
   'heights': [det(r[0],r[1],N.dot(r[i])) for i in range(3)], 'Ny par y': par(N.dot(y),y), 'y01!=0': y[0]!=0 and y[1]!=0, 'BT y': any(run(MB,y,[1])!=run(MB,y,[0])), 'AcT x': all(any(run(MA,x,[3+2*c])!=run(MA,x,[2+2*c])) for c in range(3))}
print(H)
bad=0
for L in range(MAXL+1):
  for w in itertools.product(range(8),repeat=L):
    if sum(1 for e in w if e<2)>1: continue
    a=run(MA,x,w); b=run(MB,y,w[::-1])
    for c in range(3):
      s=a.dot(C[c]).dot(b); clean=all((e&1) or e==2+2*c for e in w)
      if (s!=0)!=clean: bad+=1
print('score violations up to L=%d:'%MAXL,bad)
if len(sys.argv)>3:
  LN=['D','DT','K0','T0','K1','T1','K2','T2']
  for L in range(MAXL+1):
    for w in itertools.product(range(8),repeat=L):
      if sum(1 for e in w if e<2)>1: continue
      a=run(MA,x,w); b=run(MB,y,w[::-1])
      for c in range(3):
        s=a.dot(C[c]).dot(b); clean=all((e&1) or e==2+2*c for e in w)
        if (s!=0)!=clean: print('  viol word',[LN[e] for e in w],'colour',c,'clean' if clean else 'bad')

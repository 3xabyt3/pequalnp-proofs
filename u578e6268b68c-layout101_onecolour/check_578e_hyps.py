# tool: check_578e_hyps.py -- exact structural hyps of layout-101 SIS/SIS piece 578e6268b68c (x in Im F^3, rank G, e2, b/Gb independent, y not G-stable, Z_c(x,Gy), Z_c(x,G^2y), visible blanks) on lr3z PARAMS files
# in: PARAMS file(s) (run from a dir holding check_xstab_hyps.py)  out: one dict line per file
# by: w2 2026-12-26
# exact check of 578e6268b68c structural hyps on an lr3g/lr3z PARAMS file (colour-wise words via check_xstab_hyps)
import re,sys,sympy as sp
sys.path.insert(0,'.')
from check_xstab_hyps import side,pA,pB
def stable(D,t):
    D3=D**3; return sp.Matrix.hstack(D3,t).rank()==D3.rank()
for fn in sys.argv[1:]:
    t=open(fn).read(); P=list(map(int,re.findall(r'^PARAMS (.*)$',t,re.M)[-1].split()))
    A,u,v=side(pA,P[0:57]); B,u2,v2=side(pB,P[57:114]); x=sp.Matrix(P[114:117]); y=sp.Matrix(P[117:120]); PQ=P[120:156]
    Pm=[[sp.Matrix(PQ[6*c+3*k:6*c+3*k+3]) for k in range(2)] for c in range(3)]
    Qm=[[sp.Matrix(PQ[18+6*c+3*k:18+6*c+3*k+3]) for k in range(2)] for c in range(3)]
    M=[sum((Pm[c][k]*Qm[c][k].T for k in range(2)),sp.zeros(3,3)) for c in range(3)]
    F=A[(1,0)]; G=B[(1,0)]; b=G*y; d=G*b
    e2=lambda X: X[0,0]*X[1,1]-X[0,1]*X[1,0]+X[0,0]*X[2,2]-X[0,2]*X[2,0]+X[1,1]*X[2,2]-X[1,2]*X[2,1]
    Zb=[(x.T*M[c]*b)[0] for c in range(3)]; Zd=[(x.T*M[c]*d)[0] for c in range(3)]
    print(fn, dict(detF=F.det(), e2F=e2(F), trF=F.trace(), xImF3=stable(F,x), detG=G.det(), rkG=G.rank(), e2G=e2(G), trG=G.trace(),
      SGb=stable(G,b), bd_indep=sp.Matrix.hstack(b,d).rank()==2, SGy=stable(G,y), Zxb=Zb, Zxd=Zd,
      visA=(A[('N',1)]*x!=A[('N',0)]*x), visB=(B[('N',1)]*y!=B[('N',0)]*y), rankM=[M[c].rank() for c in range(3)]))

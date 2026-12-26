# tool: helper analysers for layout-101 SIS/SIS fits (578e6268b68c): kloop578 (score on ImF x ImG blocks), k1span578 (K1-first tensor rank), plane578 (A-orbit of Fx, invariant plane), fails578 (failing words <= 3 of a colour); args PARAMS file [colour]
# in: lr3g PARAMS file  out: text
# by: w2 2026-12-26
import re,sys,sympy as sp
sys.argv=[sys.argv[0]]+sys.argv[1:]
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
F=A[(1,0)]; G=B[(1,0)]
U=F.columnspace(); W=G.columnspace()
print('phi on ImF x ImG:', [[(a.T*C*w)[0] for w in W] for a in U])
kF=F.nullspace()[0]; kG=G.nullspace()[0]
print('phi(U,kG):',[(a.T*C*kG)[0] for a in U],' phi(kF,W):',[(kF.T*C*w)[0] for w in W],' phi(kF,kG):',(kF.T*C*kG)[0])

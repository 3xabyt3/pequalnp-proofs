# tool: check_xstab_hyps.py (layout 101 SIS/SIS screen piece hypothesis checker, 00d979e653d3)
# in: lr3g/lr3x PARAMS file(s)  out: per-hypothesis report lines
# by: w5 2026-12-25
# exact check of the 00d979e653d3 hypotheses on an lr3g PARAMS fit (layout 101, A p=110 s=101, B p=001 s=101)
import re,sys,itertools,sympy as sp
pA=[1,1,0]; pB=[0,0,1]
def side(p,prm):
    N=sp.Matrix(3,3,prm[0:9]); u=sp.Matrix(prm[9:12]); v=sp.Matrix(prm[12:15]); L={('N',0):N,('N',1):N+u*v.T}
    for c in range(3):
        q=prm[15+14*c:29+14*c]; a=sp.Matrix(q[0:3]); b=sp.Matrix(q[6:9]); h=q[12]
        K=N+a*b.T; L[(c,0)]=K
        L[(c,1)]=K+(u if p[c] else u+h*a)*((v+h*b) if p[c] else v).T
    return L,u,v
def stable(D,t):
    D3=D**3; return sp.Matrix.hstack(D3,t).rank()==D3.rank()
def check(fn,maxl=3):
    t=open(fn).read(); P=list(map(int,re.findall(r'^PARAMS (.*)$',t,re.M)[-1].split()))
    A,u,v=side(pA,P[0:57]); B,u2,v2=side(pB,P[57:114]); x=sp.Matrix(P[114:117]); y=sp.Matrix(P[117:120])
    PQ=P[120:156]
    # M_c = sum_k P_ck Q_ck^T ; guess layout P[c][k][i] then Q
    Pm=[[sp.Matrix(PQ[6*c+3*k:6*c+3*k+3]) for k in range(2)] for c in range(3)]
    Qm=[[sp.Matrix(PQ[18+6*c+3*k:18+6*c+3*k+3]) for k in range(2)] for c in range(3)]
    M=[sum((Pm[c][k]*Qm[c][k].T for k in range(2)),sp.zeros(3,3)) for c in range(3)]
    letters=[('N',0),('N',1)]+[(c,b) for c in range(3) for b in (0,1)]
    def runA(w):
        z=x
        for e in w: z=A[e]*z
        return z
    def runB(w):
        z=y
        for e in reversed(w): z=B[e]*z
        return z
    bad=[0,0,0]
    for n in range(maxl+1):
        for w in itertools.product(letters,repeat=n):
            if sum(1 for e in w if e[0]=='N')>1: continue
            for c in range(3):
                ok=all(e[1]==1 or e[0]==c for e in w); z=(runA(w).T*M[c]*runB(w))[0]
                if (z==0)==ok: bad[c]+=1
    F=A[(1,0)]; G=B[(1,0)]; d=G*G*y
    r={}
    r['wordfails']=bad
    r['detA']=[A[(c,1)].det() for c in range(3)]; r['detB']=[B[(c,1)].det() for c in range(3)]
    r['detK_A']=[A[(c,0)].det() for c in range(3)]; r['detK_B']=[B[(c,0)].det() for c in range(3)]
    r['vis']=(A[('N',1)]*x!=A[('N',0)]*x, B[('N',1)]*y!=B[('N',0)]*y)
    r['xstabF']=stable(F,x); r['ystabG']=stable(G,y)
    r['Z']=[(x.T*M[i]*d)[0] for i in (0,2)]
    kill=0
    for c in range(3):
        for dd in range(3):
            if c==dd: continue
            cl=[e for e in letters if e[1]==1 or e[0]==dd]
            for n in range(4):
                for w in itertools.product(cl,repeat=n):
                    if sum(1 for e in w if e[0]=='N')>1: continue
                    for k in range(n+1):
                        uu=w[:k]; vv=w[k:]
                        if stable(A[(c,0)],runA(uu)) and stable(B[(c,0)],runB(vv)): kill+=1
    r['killfails']=kill
    return r
for fn in sys.argv[1:]: print(fn.split('/')[-1],check(fn))

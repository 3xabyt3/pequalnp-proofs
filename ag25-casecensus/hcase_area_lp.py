"""hcase_area_lp.py H (e.g. 0,2,5,7) — NO-GO evidence for an hcase adapter (c9ba4e5b727e form, 2026-12-20): exact area LP
min sum |f S| x_S, cover F = E H, sum x_S <= 11, all boxes S x c(S) (dual constraint generation, exact separation
with cc_dfs.c). H = {0,2,5,7}: |F| 470, b 540, converges to 525.57 < b - 1 = 539 (y cap 10 not active, max y 6.15: the LP optimum; 10 rounds, 196 s at load 10). Run: python3 hcase_area_lp.py 0,2,5,7 10"""
import sys, time, numpy as np, scipy.sparse as sp
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'), os.path.dirname(os.path.abspath(__file__))]
import ag25 as g, cc_box
from scipy.optimize import linprog
LP_METHOD = 'highs-ipm'  # scipy linprog method; `--lp-method highs` = old dual simplex (switched 2026-12-21)
if '--lp-method' in sys.argv:
    _i = sys.argv.index('--lp-method'); LP_METHOD = sys.argv[_i + 1]; del sys.argv[_i:_i + 2]
t0=time.time()
Z=np.array([[(g.M[i]>>j)&1==0 for j in range(30)] for i in range(25)])
def cols(S):
    c=(1<<30)-1
    for i in S: c&=g.ZROW[i]
    return c
def cellmask(S):
    c=cols(S); m=np.zeros((25,30),bool)
    for i in S:
        for j in range(30):
            if c>>j&1: m[i,j]=True
    return m
H=[int(x) for x in sys.argv[1].split(',')]
YCAP=float(sys.argv[2]) if len(sys.argv)>2 else 3.0
F=Z&~cellmask([0,1,5,6,13,23])&~cellmask([5,13,17,20])&~cellmask(H)
nF=F.sum(); b=max(532,nF+70); print('F',nF,'b',b)
cells=np.argwhere(F); n=len(cells); cid=-np.ones((25,30),int)
for k,(i,j) in enumerate(cells): cid[i,j]=k
def crow(S,C):
    v=np.zeros(n+1); a=0
    for i in range(25):
        if S>>i&1:
            for j in range(30):
                if C>>j&1:
                    a+=1
                    if cid[i,j]>=0: v[cid[i,j]]=1
    v[n]=-1; return v,a
cons=[];rhs=[]; seen=set()
Y=F*1.3; mu=0.0
for it in range(80):
    W=(Y-1)*Z
    cnt,out,vm,nodes=cc_box.enum(W,g.ZROW,(1<<25)-1,mu+1e-7,kmax=3000)
    mustar=max(0.0,vm,mu)
    lb=Y.sum()-11*max(0.0,vm if cnt else mu)
    print(it,'mu',round(mu,4),'viol',cnt,'vmax',round(vm,4),'nodes',nodes,'LB',round(Y.sum()-11*max(mu,vm if cnt else 0),3),'need >',b-1,round(time.time()-t0,1),flush=True)
    if cnt==0: break
    for v,S,C in out:
        if (S,C) in seen: continue
        seen.add((S,C)); r,a=crow(S,C); cons.append(r); rhs.append(a)
    r=linprog(np.concatenate([-np.ones(n),[11.0]]),A_ub=sp.csr_matrix(np.array(cons)),b_ub=np.array(rhs,float),bounds=[(0,YCAP)]*n+[(0,None)],method=LP_METHOD)
    Y=np.zeros((25,30)); Y[F]=r.x[:n]; mu=r.x[n]; print('   lp',-r.fun,len(cons))
print('final max y',Y.max(),'cap',YCAP,'at cap',int((Y>=YCAP-1e-6).sum()))

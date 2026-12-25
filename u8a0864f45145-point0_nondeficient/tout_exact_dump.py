# tool: EXACT (Fractions) check of the T-OUT lemma on the e=2810 A-box configs (cfgs_case0.pkl from cfg_dump.py):
#   T = R13 (3 collinear points, 14 columns). For r in T lying in k>=1 of the five boxes through 0:
#   D_r >= k+2 (box 13 + a box covering cell (r, line 0t'), t' in T\{r}: non-G, not box 13); r in H => D_r in {4,5} =>
#   nb = D_r-k-1 in {3-k,4-k}, nb>=1 further boxes cover U_r (lines not through r, not in C13, not in the G-boxes through r);
#   s_r >= 1/3 + sum_{G∋r} 1/|R_i| + minsum(|U_r|,nb) (rho(u) = max rows of a closed box with >= u columns),
#   Pi_rr >= projection on the 6 known vectors. If 10000 s + 2000 Pi_rr >= 6720 for every admissible nb: r not in H.
#   Then F1 = 10000 s_0 + 108.46 sum_i 1/(|R_i| - #out points in R_i) + 2000 Pi_00(6 vectors) < 6720 is necessary.
# argv: fixed | all (all = the 240 placements of T; exact)   out: counts closed/open, exact worst F1
# by: Fable consult 2026-12-25 for w2, unit 8a0864f45145
import pickle,collections,itertools,sys,time
from fractions import Fraction as Fr
from functools import lru_cache
pc=lambda x: bin(x).count('1')
def inc(p,j):
    if j<25: return p%5==(j//5*(p//5)+j%5)%5
    return p//5==j-25
INC=[[inc(p,j) for j in range(30)] for p in range(25)]
T=[[(-157 if INC[p][j] else 43) for j in range(30)] for p in range(25)]
mx=collections.defaultdict(int); nbx=0
for l in open('boxes0.txt'):
    c,r=map(int,l.split()); mx[pc(c)]=max(mx[pc(c)],pc(r)); nbx+=1
RHO=[0]*32
for u in range(30,0,-1): RHO[u]=max(RHO[u+1],mx.get(u,0))
print('boxes through 0:',nbx,'rho(1..14)',RHO[1:15])
@lru_cache(None)
def minsum(u,nb):
    if nb==0: return Fr(0) if u==0 else None
    best=None
    for a in range(0,u+1):
        if RHO[max(a,1)]==0: continue
        rest=minsum(u-a,nb-1)
        if rest is None: continue
        v=Fr(1,RHO[max(a,1)])+rest
        if best is None or v<best: best=v
    return best
def V(cm): return [sum(T[p][j] for j in range(30) if cm>>j&1) for p in range(25)]
def gs(vs):
    basis=[]
    for v in vs:
        w=[Fr(x) for x in v]
        for u,uu in basis:
            d=sum(a*b for a,b in zip(w,u))/uu
            w=[a-d*b for a,b in zip(w,u)]
        ww=sum(a*a for a in w)
        if ww: basis.append((w,ww))
    return basis
def diag(basis,q): return sum(w[q]*w[q]/ww for w,ww in basis)
lines3=[]
for j in range(30):
    pts=[p for p in range(25) if INC[p][j]]
    if 0 in pts: continue
    lines3+=list(itertools.combinations(pts,3))
vals=pickle.load(open('cfgs_case0.pkl','rb'))
bad=[v for v in vals if v[0]<6720]
places=[(5,6,7)] if sys.argv[1]=='fixed' else lines3
OPENP=[]; K=Fr(10846,100); res=collections.Counter(); worst=None; t0=time.time(); n6=0
for F0,p,cfg in bad:
    cols=[c for c,r in cfg]; rows=[r for c,r in cfg]
    b5=gs([V(c) for c in cols]); s0=sum(Fr(1,pc(r)) for r in rows)
    assert Fr(1010846,100)*s0+2000*diag(b5,0)==F0
    for Tt in places:
        C13=sum(1<<j for j in range(30) if not any(INC[q][j] for q in Tt)); assert pc(C13)==14
        w=[Fr(x) for x in V(C13)]
        for u,uu in b5:
            d=sum(a*b for a,b in zip(w,u))/uu
            w=[a-d*b for a,b in zip(w,u)]
        ww=sum(a*a for a in w); b6=b5+([(w,ww)] if ww else [])
        F6=Fr(1010846,100)*s0+2000*diag(b6,0)
        if F6<6720: n6+=1
        out=[]
        for r in Tt:
            Gi=[i for i in range(5) if rows[i]>>r&1]; k=len(Gi)
            if k==0: continue
            if k>=4: out.append(r); continue          # D_r >= 6
            cov=C13
            for i in Gi: cov|=cols[i]
            U=[j for j in range(30) if not INC[r][j] and not cov>>j&1]
            base=Fr(1,3)+sum(Fr(1,pc(rows[i])) for i in Gi); pr=diag(b6,r); ok=True
            for D in (4,5):
                nb=D-k-1
                if nb<1: continue
                ms=minsum(len(U),nb)
                if ms is not None and 10000*(base+ms)+2000*pr<6720: ok=False
            if ok: out.append(r)
        F1=10000*s0+2000*diag(b6,0)+K*sum(Fr(1,pc(rows[i])-sum(rows[i]>>r&1 for r in out)) for i in range(5))
        res['closed' if F1>=6720 else 'open']+=1
        if F1<6720:
            res['open: T-points in G-boxes not shown out',sum(1 for r in Tt if r not in out and any(rows[i]>>r&1 for i in range(5)))]+=1
            OPENP.append((float(6720-F6),Tt,out,cfg))
            if worst is None or F1<worst[0]: worst=(F1,Tt,out,F0,F6,cfg)
    if time.time()-t0>270: print('TIMEOUT partial',flush=True); break
print('mode',sys.argv[1],'pairs',sum(v for k,v in res.items() if k in('closed','open')),'below 6720 with box 13 only',n6)
for a,b in sorted(res.items(),key=str): print(a,b)
if worst: print('worst F1 = %s = %.6f'%(worst[0],float(worst[0])),'T',worst[1],'out',worst[2],'F0 %.4f F6 %.4f'%(float(worst[3]),float(worst[4])),'cfg',list(worst[5]))

pickle.dump(OPENP,open('open_placements.pkl','wb')); print('dumped',len(OPENP))

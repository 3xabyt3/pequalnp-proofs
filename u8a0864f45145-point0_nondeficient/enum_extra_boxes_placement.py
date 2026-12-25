# w2 12-25 8a0864f45145: Fable's worst open (config, T placement) pair: exact extra-box enumeration for every non-out point
import time, numpy as np
from fractions import Fraction as Fr
def inc(p,j):
    if j<25: return p%5==(j//5*(p//5)+j%5)%5
    return p//5==j-25
T=np.array([[(-157 if inc(p,j) else 43) for j in range(30)] for p in range(25)],dtype=float)
pc=lambda x: bin(x).count('1')
def pt(x,y): return 5*(x%5)+(y%5)
def tr_line(j,dx,dy):
    if j>=25: return 25+((j-25+dx)%5)
    m,c=j//5,j%5; return 5*m+((c+dy-m*dx)%5)
def tr_box(c,r,dx,dy):
    c2=0; r2=0
    for j in range(30):
        if c>>j&1: c2|=1<<tr_line(j,dx,dy)
    for p in range(25):
        if r>>p&1: r2|=1<<pt(p//5+dx,p%5+dy)
    return c2,r2
def Vv(c): return T[:,[j for j in range(30) if c>>j&1]].sum(1)
def piq(q,cs):
    M=np.array([Vv(c) for c in cs]); G=M@M.T; b=M[:,q]
    x=np.linalg.lstsq(G,b,rcond=None)[0]; return float(b@x)
B0=[tuple(map(int,l.split())) for l in open('boxes0.txt')]
cfg=[(268509698, 22046085), (272892040, 20978355), (335560720, 11541519), (413274436, 10486097), (554174468, 584297)]
TP=(1,14,18); OUT={1,14}
CT=sum(1<<j for j in range(30) if not any(inc(p,j) for p in TP))
K=1084600/10000
s0=sum(1/pc(r) for c,r in cfg); F6=10108.46*s0+2000*piq(0,[c for c,r in cfg]+[CT])
rows=[set(q for q in range(25) if r>>q&1) for c,r in cfg]
def hgain(Z): return K*sum(1/len(R-Z)-1/len(R) for R in rows if R-Z)
print('F6 %.4f gap %.4f gain(out) %.4f'%(F6,6720-F6,hgain(OUT)),flush=True)
t0=time.time(); Z=set(OUT); res=[]
pts=sorted(set().union(*rows)-{0}-OUT, key=lambda q:-sum(q in R for R in rows))
for q in pts:
    if time.time()-t0>250: print('TIME at',q); break
    known=[c for c,r in cfg if r>>q&1]+([CT] if q in TP else [])
    sk=sum(1/pc(r) for c,r in cfg if r>>q&1)+(1/3 if q in TP else 0)
    nb=len(known); kmax=5-nb; kmin=max(4-nb,0)
    miss=sum(1<<j for j in range(30) if not inc(q,j)); cov=0
    for c in known: cov|=c
    U=[j for j in range(30) if (miss&~cov)>>j&1]
    if kmax<1 and U: Z.add(q); res.append((q,'D>=6')); continue
    BQ=[tr_box(c,r,q//5,q%5) for c,r in B0]
    CM=np.array([[b[0]>>j&1 for j in range(30)] for b in BQ],dtype=bool); RW=np.array([pc(b[1]) for b in BQ])
    best=None
    if kmin==0 and not U: best=10000*sk+2000*piq(q,known)
    if kmin<=1<=kmax:
        c1=(np.all(CM[:,U],axis=1) if U else np.ones(len(BQ),bool))&(10000*(sk+1/RW)<6720)
        for i in np.nonzero(c1)[0]:
            f=10000*(sk+1/RW[i])+2000*piq(q,known+[BQ[i][0]]); best=f if best is None else min(best,f)
    if kmax>=2 and U:
        ok1=CM[:,U[0]]&(10000*(sk+1/RW+1/20)<6720)
        for i1 in np.nonzero(ok1)[0]:
            rest=[j for j in U if not CM[i1,j]]
            cand=(np.all(CM[:,rest],axis=1) if rest else np.ones(len(BQ),bool))&(10000*(sk+1/RW[i1]+1/RW)<6720)
            for i2 in np.nonzero(cand)[0]:
                f=10000*(sk+1/RW[i1]+1/RW[i2])+2000*piq(q,known+[BQ[i1][0],BQ[i2][0]]); best=f if best is None else min(best,f)
    k3=kmax>=3
    res.append((q,nb,len(U),None if best is None else round(best,3),'k3 unchecked' if k3 else ''))
    if best is None or best>=6720:
        if not k3: Z.add(q)
    print(res[-1],flush=True)
print('Z',sorted(Z),'gain %.4f vs gap %.4f'%(hgain(Z),6720-F6),'CLOSED' if hgain(Z)>=6720-F6 else 'open')

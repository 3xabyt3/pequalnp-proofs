# tool: enum_extra_boxes_point -- exact lower bound on f(q) = 10000 s_q + 2000 Pi_q for a point q of an open config (open5.pkl from check_point0_nondeficient_cover.py): enumerates the actual closed boxes through q (translates of boxes0.txt) that cover the lines missing q left uncovered by q's known boxes (k = 1 or 2 extra boxes), numpy projection; min f >= 6720 = q not deficient (outside H)
# in: boxes0.txt, open5.pkl in the cwd   out: per (config, point): pairs checked, min f with 1 / 2 extra boxes
# by: w2 2026-12-25 (8a0864f45145: near points with local margin 39.18 have min f 7557.1)
import pickle, sys, time, itertools
import numpy as np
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
B0=[tuple(map(int,l.split())) for l in open('boxes0.txt')]
def Vv(c): return T[:,[j for j in range(30) if c>>j&1]].sum(1)
def piq(q,cs):
    M=np.array([Vv(c) for c in cs]); G=M@M.T; b=M[:,q]
    x=np.linalg.lstsq(G,b,rcond=None)[0]; return float(b@x)
C13=sum(1<<j for j in range(30) if not any(inc(p,j) for p in (5,6,7)))
OPEN=pickle.load(open('open5.pkl','rb'))
t0=time.time()
for ci,(cfg,Z,gap,gain,marg) in enumerate(OPEN):
    for (mg,q,nb,m) in marg:
        if mg>1300 or ci not in (0,2): continue
        rows=[r for c,r in cfg]
        known=[c for c,r in cfg if r>>q&1]+([C13] if q in (5,6,7) else [])
        sk=sum(1/pc(r) for c,r in cfg if r>>q&1)+(1/3 if q in (5,6,7) else 0)
        miss=sum(1<<j for j in range(30) if not inc(q,j)); cov=0
        for c in known: cov|=c
        U=miss&~cov
        dx,dy=q//5,q%5
        BQ=[tr_box(c,r,dx,dy) for c,r in B0]
        assert all(r>>q&1 for c,r in BQ[:50])
        u0=(U&-U).bit_length()-1
        best=None; n=0
        best1=None
        CM=np.array([[b[0]>>j&1 for j in range(30)] for b in BQ],dtype=bool)
        RW=np.array([pc(b[1]) for b in BQ])
        Ul=[j for j in range(30) if U>>j&1]
        c1=np.all(CM[:,Ul],axis=1)&(10000*(sk+1/RW)<6720)
        for i in np.nonzero(c1)[0]:
            f=10000*(sk+1/RW[i])+2000*piq(q,known+[BQ[i][0]])
            if best1 is None or f<best1: best1=f
        ok1=CM[:,u0]&(10000*(sk+1/RW+1/20)<6720)
        for i1 in np.nonzero(ok1)[0]:
            b1=BQ[i1]; rest=[j for j in range(30) if (U&~b1[0])>>j&1]
            cand=np.all(CM[:,rest],axis=1) if rest else np.ones(len(BQ),bool)
            cand&=(10000*(sk+1/RW[i1]+1/RW)<6720)
            for i2 in np.nonzero(cand)[0]:
                b2=BQ[i2]; n+=1
                f=10000*(sk+1/RW[i1]+1/RW[i2])+2000*piq(q,known+[b1[0],b2[0]])
                if best is None or f<best[0]: best=(f,b1,b2)
            if time.time()-t0>270: print('TIME'); break
        print('cfg',ci,'q',q,'nb',nb,'m',m,'local margin %.2f'%mg,'pairs checked',n,'min f 2 extra',None if best is None else '%.3f'%best[0],'min f 1 extra',best1,'(nb',nb,'so k<=',5-nb,')', flush=True)

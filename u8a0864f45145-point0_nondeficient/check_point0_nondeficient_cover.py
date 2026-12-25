# tool: check_point0_nondeficient_cover -- e=2810 five-box configs through point 0 (box A ⊇ {0,1,2,3}, shapes A(10,4),(10,5)x3,(6,9); DFS from paidplan_point0/check_boxlevel_pattern42.py) + a 3x14 box {5,6,7} (box 13): F = 10108.46 s + 2000 Pi_00 with box 13 in the projection; per open config the min number of box points outside H that pay the gap; NON-DEFICIENT points (box-13 bonus 516.2, cover-aware s_q: uncovered lines missing q need extra boxes through q with rows <= rho(c)); H-term closure count; open configs to open5.pkl
# in: boxes0.txt (paidplan_point0/enum_closed_boxes_point0.py) in the cwd; argv: case 0 (edit C13 points for another box 13)   out: stdout counts per stage; open5.pkl
# by: w2 2026-12-25 (8a0864f45145: 180 -> 79 (box 13) -> 74/79 closed by cover-aware non-deficiency; with extra_boxes 77/79)
import sys, os, collections, time
from fractions import Fraction as Fr
D=os.getcwd()
def inc(p,j):
    if j<25: return p%5==(j//5*(p//5)+j%5)%5
    return p//5==j-25
T=[[(-157 if inc(p,j) else 43) for j in range(30)] for p in range(25)]
pc=lambda x: bin(x).count('1')
LINES=[j for j in range(30) if not inc(0,j)]
CASES=[((10,4),[(10,5),(10,5),(10,5),(6,9)]),((13,3),[(10,5),(10,5),(8,6),(6,9)])]
Ash,rest=CASES[int(sys.argv[1])]
need=set(rest)|{Ash}
byshape=collections.defaultdict(list)
for l in open(D+'/boxes0.txt'):
    c,r=map(int,l.split()); sh=(pc(r),pc(c))
    if sh in need: byshape[sh].append((c,r))
isA=lambda b: (b[1]&15)==15 and pc(b[1])>=6
idx=collections.defaultdict(list)
for sh,lst in byshape.items():
    for b in lst:
        for j in LINES:
            if b[0]>>j&1: idx[(sh,j)].append(b)
def V(c): return [sum(T[p][j] for j in range(30) if c>>j&1) for p in range(25)]
def pi00(cs):
    basis=[]; tot=Fr(0)
    for c in cs:
        w=[Fr(x) for x in V(c)]
        for u,uu in basis:
            d=sum(a*b for a,b in zip(w,u))/uu
            w=[a-d*b for a,b in zip(w,u)]
        ww=sum(a*a for a in w)
        if ww: basis.append((w,ww)); tot+=w[0]*w[0]/ww
    return tot
K=Fr(1010846,100)
found=set(); nodes=0; t0=time.time()
L0=sum(1<<j for j in LINES)
def dfs(chosen,rem,cnt,exc):
    global nodes
    nodes+=1
    cov=0
    for j in LINES:
        if cnt.get(j,0): cov|=1<<j
    if not rem:
        if cov==L0 and sorted(v for v in cnt.values() if v>1)==[2,4]: found.add(tuple(sorted(chosen)))
        return
    U=L0&~cov
    if pc(U)>sum(c for r,c in rem): return
    for sh in set(rem):
        r2=list(rem); r2.remove(sh)
        if U:
            j=(U&-U).bit_length()-1; cand=idx[(sh,j)]
        else:
            cand=byshape[sh]
        for b in cand:
            ov=pc(b[0]&cov); e2=exc+ov
            if e2>4: continue
            c2=dict(cnt); bad=False
            for j in LINES:
                if b[0]>>j&1:
                    c2[j]=c2.get(j,0)+1
                    if c2[j]>4: bad=True; break
            if bad: continue
            # at most one line with count >= 3, at most two lines with count >= 2
            hi=[v for v in c2.values() if v>=2]
            if len(hi)>2 or sum(1 for v in hi if v>=3)>1: continue
            dfs(chosen+[b],r2,c2,e2)
for a in byshape[Ash]:
    if not isA(a): continue
    dfs([a],list(rest),{j:1 for j in LINES if a[0]>>j&1},0)
    if time.time()-t0>200: print('TIME OUT (partial)'); break
print('case',Ash,rest,'valid configurations',len(found),'nodes',nodes,'%.0fs'%(time.time()-t0),flush=True)
vals=[]
for cfg in found:
    s=sum(Fr(1,pc(r)) for c,r in cfg); p=pi00([c for c,r in cfg]); vals.append((K*s+2000*p,p,cfg))
vals.sort(key=lambda v:v[0])
if vals:
    print('min F =',vals[0][0],'= %.6f'%float(vals[0][0]),'Pi00 %.6f'%float(vals[0][1]),'below 6720:',sum(1 for v in vals if v[0]<6720),'max F %.3f'%float(vals[-1][0]))
    print('argmin (colmask,rowmask):',list(vals[0][2]))

C13=sum(1<<j for j in range(30) if not any(inc(p,j) for p in (5,6,7)))
print('C13 lines',pc(C13),'V13(0)',V(C13)[0])
v13=[]
for F0,p,cfg in vals:
    s=sum(Fr(1,pc(r)) for c,r in cfg); p6=pi00([c for c,r in cfg]+[C13]); v13.append((K*s+2000*p6,p6,F0,cfg))
v13.sort(key=lambda v:v[0])
print('WITH BOX 13: min F =','%.6f'%float(v13[0][0]),'below 6720:',sum(1 for v in v13 if v[0]<6720),'gain at old argmin %.4f'%float(min(v[0]-v[2] for v in v13)))
import itertools
need=[]; FORCED=[]
for F13,p6,F0,cfg in v13:
    if F13>=6720: continue
    gap=6720-F13
    rows=[[q for q in range(25) if r>>q&1] for c,r in cfg]
    pts=sorted(set(q for R in rows for q in R)-{0})
    best=None
    for k in range(0,4):
        for Z in itertools.combinations(pts,k):
            Zs=set(Z)
            if any(len(set(R)-Zs)==0 for R in rows): continue
            d=sum(Fr(1,len(set(R)-Zs))-Fr(1,len(R)) for R in rows)
            if Fr(1084600,10000)*d>=gap: best=k; break
        if best is not None: break
    need.append(best if best is not None else 99)
    mult={q:sum(1 for R in rows if q in R)+(1 if q in (5,6,7) else 0) for q in range(1,25)}
    forced=[q for q in mult if mult[q]>=6]
    m567=tuple(mult[q]-1 for q in (5,6,7))
    FORCED.append((best,len(forced),m567,max(mult.values())))
import collections
print('points outside H needed (min k) histogram over configs below 6720 with box 13:',sorted(collections.Counter(need).items()))
print('(k needed, #points with D>=6 forced, G-mult of 5,6,7, max mult):',sorted(collections.Counter(FORCED).items()))
def piq(q,cs):
    basis=[]; tot=Fr(0)
    for c in cs:
        w=[Fr(x) for x in V(c)]
        for u,uu in basis:
            d=sum(a*b for a,b in zip(w,u))/uu
            w=[a-d*b for a,b in zip(w,u)]
        ww=sum(a*a for a in w)
        if ww: basis.append((w,ww)); tot+=w[q]*w[q]/ww
    return tot
res=collections.Counter(); ex=None
for F13,p6,F0,cfg in v13:
    if F13>=6720: continue
    gap=6720-F13
    rows=[set(q for q in range(25) if r>>q&1) for c,r in cfg]
    Z=set()
    for q in (5,6,7):
        bx=[i for i,R in enumerate(rows) if q in R]
        nb=len(bx)+1
        extra=max(0,4-nb)   # D>=4 for H points: extra boxes, each >= 1/20 in s
        s=Fr(1,3)+sum(Fr(1,len(rows[i])) for i in bx)+Fr(extra,20)
        P=piq(q,[cfg[i][0] for i in bx]+[C13])
        if 10000*s+2000*P>=6720: Z.add(q)
    d=sum(Fr(1,len(R-Z))-Fr(1,len(R)) for R in rows if R-Z)
    ok=Fr(1084600,10000)*d>=gap
    res[(len(Z),ok)]+=1
    if not ok and ex is None: ex=(cfg,Z,float(gap))
print('5,6,7 non-deficient count / closes:',sorted(res.items()),'first open',ex)
res=collections.Counter(); ex=None
for F13,p6,F0,cfg in v13:
    if F13>=6720: continue
    gap=6720-F13
    rows=[set(q for q in range(25) if r>>q&1) for c,r in cfg]
    Z=set()
    for q in range(1,25):
        bx=[i for i,R in enumerate(rows) if q in R]
        if not bx: continue
        in13=q in (5,6,7)
        nb=len(bx)+(1 if in13 else 0)
        s=(Fr(1,3) if in13 else 0)+sum(Fr(1,len(rows[i])) for i in bx)+Fr(max(0,4-nb),20)
        P=piq(q,[cfg[i][0] for i in bx]+([C13] if in13 else []))
        if 10000*s+2000*P>=6720: Z.add(q)
    d=sum(Fr(1,len(R-Z))-Fr(1,len(R)) for R in rows if R-Z)
    ok=Fr(1084600,10000)*d>=gap
    res[(len(Z),ok)]+=1
    if not ok and ex is None: ex=(cfg,sorted(Z),float(gap),float(Fr(1084600,10000)*d))
print('ALL POINTS non-deficient |Z| / closes:',sorted(res.items()),'first open',ex)
RHO={1:20,2:16,3:13,4:11,5:10,6:8,7:7,8:6,9:6,10:5,11:4,12:4,14:3,15:3,19:2,24:1}
def rmax(c): 
    v=[RHO[k] for k in RHO if k>=c]; return max(v) if v else 0
import functools
@functools.lru_cache(None)
def minsum(m,k):
    # min sum of 1/rows over k boxes with sum of columns >= m (each box >= 1 column)
    if k==0: return Fr(0) if m<=0 else None
    best=None
    for c in range(1,25):
        r=rmax(c)
        if not r: continue
        sub=minsum(max(0,m-c),k-1)
        if sub is None: continue
        v=Fr(1,r)+sub
        if best is None or v<best: best=v
    return best
res=collections.Counter(); ex=None; zs=collections.Counter(); OPEN=[]
for F13,p6,F0,cfg in v13:
    if F13>=6720: continue
    gap=6720-F13
    rows=[set(q for q in range(25) if r>>q&1) for c,r in cfg]
    Z=set(); MARG=[]
    for q in range(1,25):
        bx=[i for i,R in enumerate(rows) if q in R]
        in13=q in (5,6,7)
        nb=len(bx)+(1 if in13 else 0)
        if nb==0: continue
        miss=sum(1<<j for j in range(30) if not inc(q,j))
        cov=0
        for i in bx: cov|=cfg[i][0]
        if in13: cov|=C13
        m=pc(miss&~cov)
        best=None
        for k in range(max(4-nb,1 if m else 0), 5-nb+1):
            v=minsum(m,k)
            if v is not None and (best is None or v<best): best=v
        if best is None: Z.add(q); continue      # needs D>=6
        s=(Fr(1,3) if in13 else 0)+sum(Fr(1,len(rows[i])) for i in bx)+best
        P=piq(q,[cfg[i][0] for i in bx]+([C13] if in13 else []))
        if 10000*s+2000*P>=6720: Z.add(q)
        else: MARG.append((float(6720-10000*s-2000*P),q,nb,m))
    d=sum(Fr(1,len(R-Z))-Fr(1,len(R)) for R in rows if R-Z)
    ok=Fr(1084600,10000)*d>=gap
    res[(len(Z),ok)]+=1
    if not ok: OPEN.append((cfg,sorted(Z),float(gap),float(Fr(1084600,10000)*d),sorted(MARG)[:4]))
    if not ok and ex is None: ex=(cfg,sorted(Z),float(gap),float(Fr(1084600,10000)*d))
print('COVER-AWARE non-deficient |Z| / closes:',sorted(res.items()),'first open',ex)

import pickle; pickle.dump(OPEN,open('open5.pkl','wb'))
for o in OPEN: print('OPEN',o)

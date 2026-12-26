# fiber test (Fable 2026-12-26): for an exact (A,B,x,y) [lr3g PARAMS file], list clean words w (colour i) whose tensor is killed
# by dirty words sharing the right run (b parallel) [B-fiber] or the left run [A-fiber]. C-free, exact Fractions.
import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spanfit_lib import *
NM2=['nf','nt','K0','D0','K1','D1','K2','D2']
def runs(A,B,x,y,w):
    a=x
    for e in w: a=mv(A[e],a)
    b=y
    for e in reversed(w): b=mv(B[e],b)
    return a,b
def par(u,v):
    return all(u[i]*v[j]==u[j]*v[i] for i in range(3) for j in range(i+1,3))
def nzv(u): return any(t!=0 for t in u)
def minimal(vecs,names,target):
    idx=list(range(len(vecs)))
    for i in list(idx):
        rest=[j for j in idx if j!=i]
        if rank([vecs[j] for j in rest])==rank([vecs[j] for j in rest]+[target]): idx=rest
    return [names[j] for j in idx]
def nm(w): return '['+','.join(NM2[e] for e in w)+']'
def main(f,maxl=3,cols=(0,1,2),limit=12):
    p=load(f)
    A=side(p[0:57],[2,1,1],[2,0,0]); B=side(p[57:114],[0,1,1],[0,0,0]); x=[Fr(t) for t in p[114:117]]; y=[Fr(t) for t in p[117:120]]
    W=words(maxl); RU={w:runs(A,B,x,y,w) for w in W}
    for c in cols:
        out=[]; nz=0; nB=0; nA=0
        dirty=[w for w in W if not clean(w,c)]
        for w in W:
            if not clean(w,c): continue
            a,b=RU[w]
            if not nzv(a) or not nzv(b): nz+=1; out.append(('ZERO',nm(w),[])); continue
            S=[w2 for w2 in dirty if nzv(RU[w2][1]) and nzv(RU[w2][0]) and par(RU[w2][1],b)]
            if S and rank([RU[w2][0] for w2 in S])==rank([RU[w2][0] for w2 in S]+[a]):
                nB+=1; out.append(('Bfib',nm(w),minimal([RU[w2][0] for w2 in S],[nm(w2) for w2 in S],a)))
            S=[w2 for w2 in dirty if nzv(RU[w2][0]) and nzv(RU[w2][1]) and par(RU[w2][0],a)]
            if S and rank([RU[w2][1] for w2 in S])==rank([RU[w2][1] for w2 in S]+[b]):
                nA+=1; out.append(('Afib',nm(w),minimal([RU[w2][1] for w2 in S],[nm(w2) for w2 in S],b)))
        print(f.split('/')[-1],'colour',c,'zero',nz,'Bfib',nB,'Afib',nA)
        out.sort(key=lambda t:(len(t[2]),len(t[1])))
        for t in out[:limit]: print('   ',t[0],t[1],'<=',' '.join(t[2]))
if __name__=='__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv)>2 else 3, limit=int(sys.argv[3]) if len(sys.argv)>3 else 12)

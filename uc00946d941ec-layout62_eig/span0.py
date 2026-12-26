# exact per-colour bad-span test on random points of the c009 linear stratum (A0x=0, w0.A(K0)x=0, v'.B0y=0, v'.p1=0)
import random, sys, itertools
from fractions import Fraction as Fr
R=lambda: Fr(random.randint(-3,3))
def mv(M,z): return [sum(M[i][j]*z[j] for j in range(3)) for i in range(3)]
def outer(a,b): return [[a[i]*b[j] for j in range(3)] for i in range(3)]
def add(M,N): return [[M[i][j]+N[i][j] for j in range(3)] for i in range(3)]
def dot(a,b): return sum(p*q for p,q in zip(a,b))
def cross(a,b): return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def rv(): return [R() for _ in range(3)]
def rm(): return [rv() for _ in range(3)]
def rank(rows):
    rows=[r[:] for r in rows]; rk=0; n=len(rows[0]) if rows else 0
    for c in range(n):
        p=next((i for i in range(rk,len(rows)) if rows[i][c]!=0),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]!=0:
                f=rows[i][c]/rows[rk][c]; rows[i]=[a-f*b for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def model(seed):
    random.seed(seed)
    x=[R() or Fr(1),Fr(0),R()]
    A0=rm(); r=[Fr(1),Fr(0),Fr(0)]; Ax=mv(A0,x); A0=add(A0,outer([-t/x[0] for t in Ax],r))
    u,v=rv(),rv(); a0,a1,b0,b1=rv(),rv(),rv(),rv(); h0,h1=R(),R()
    AK0=add(add(A0,outer(a0,b0)),outer(a1,b1)); s=mv(AK0,x)
    w0=[v[i]+h0*b0[i]+h1*b1[i] for i in range(3)]
    k=next(i for i in range(3) if s[i]!=0); e=[Fr(0)]*3; e[k]=Fr(1)
    t=-dot(w0,s)/s[k]; v=[v[i]+t*e[i] for i in range(3)]; w0=[v[i]+h0*b0[i]+h1*b1[i] for i in range(3)]
    A={0:A0,1:add(A0,outer(u,v)),2:AK0,3:add(AK0,outer(u,w0))}
    for c in (1,2):
        al,be,g=rv(),rv(),R(); K=add(A0,outer(al,be)); A[2+2*c]=K; A[3+2*c]=add(K,outer([u[i]+g*al[i] for i in range(3)],v))
    y=rv(); B0=rm(); p1=rv(); vp=cross(mv(B0,y),p1); up=rv()
    B={0:B0,1:add(B0,outer(up,vp)),2:B0,3:add(B0,outer(up,vp))}
    for c in (1,2):
        p=p1 if c==1 else rv(); q,g=rv(),R(); K=add(B0,outer(p,q)); B[2+2*c]=K; B[3+2*c]=add(K,outer([up[i]+g*p[i] for i in range(3)],vp))
    return A,B,x,y
def words(maxl):
    out=[()]
    for L in range(1,maxl+1):
        for w in itertools.product(range(8),repeat=L):
            nb=sum(e<2 for e in w)
            if nb>1 or (L==3 and nb>0): continue
            out.append(w)
    return out
def clean(w,c): return all(e%2==1 or e==2+2*c for e in w)
def tens(A,B,x,y,w):
    a=x
    for e in w: a=mv(A[e],a)
    b=y
    for e in reversed(w): b=mv(B[e],b)
    return [a[i]*b[j] for i in range(3) for j in range(3)]
NM='nf nt K0 D0 K1 D1 K2 D2'.split()
if __name__=='__main__':
    maxl=int(sys.argv[1]); seeds=int(sys.argv[2])
    W=words(maxl)
    for sd in range(seeds):
        A,B,x,y=model(sd)
        T={w:tens(A,B,x,y,w) for w in W}
        out=[]
        for c in range(3):
            bad=[T[w] for w in W if not clean(w,c)]; rb=rank(bad)
            inside=[w for w in W if clean(w,c) and rank(bad+[T[w]])==rb]
            out.append(f"c{c} rank {rb} clean-in-span {len(inside)} {[ '.'.join(NM[e] for e in w) for w in inside][:6]}")
        print(sd,' | '.join(out))

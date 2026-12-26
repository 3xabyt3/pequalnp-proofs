# independent exact check of the c00946d941ec statement's hypotheses on an lr3g PARAMS model; prints each failing hypothesis
import os,sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spanfit_lib import *
p=load(sys.argv[1]); maxl=int(sys.argv[2]) if len(sys.argv)>2 else 2
A=side(p[0:57],[2,1,1],[2,0,0]); B=side(p[57:114],[0,1,1],[0,0,0]); x=[Fr(t) for t in p[114:117]]; y=[Fr(t) for t in p[117:120]]
C=[[[Fr(p[120+9*c+3*i+j]) for j in range(3)] for i in range(3)] for c in range(3)]
nf,nt,K,D=0,1,(lambda c:2+2*c),(lambda c:3+2*c)
def Z(z): return all(mv(B[D(c)],z)==mv(B[K(c)],z) for c in range(3))
def Yx(c): return (1 if Z(mv(B[K(c)],y)) else 0)+(2 if Z(mv(B[D(c)],y)) else 0)
def sc(Cm,a,b): return sum(Cm[i][j]*a[i]*b[j] for i in range(3) for j in range(3))
def Xr(w):
    a=x
    for e in w: a=mv(A[e],a)
    return a
def Br(w):  # Gx B y w = foldl over w
    b=y
    for e in w: b=mv(B[e],b)
    return b
fails=[]
def H(name,ok):
    if not ok: fails.append(name)
H('B nt11 != nf11', B[nt][1][1]!=B[nf][1][1]); H('x0,y0 !=0', x[0]!=0 and y[0]!=0)
E=mv(A[nt],x); c=1
Y=lambda w: Br([K(c),K(0)]+list(reversed(w)))
F=lambda w: sc(C[c],mv(A[K(c)],E),Y(w))
G=lambda w: mv(A[D(0)],Xr(w))!=mv(A[K(0)],Xr(w))
# Fx forms are built in by side(); score hyp:
W=words(maxl); bad=0
for w in W:
    for i in range(3):
        s=sc(C[i],Xr(w),Br(list(reversed(w))))
        if (s!=0)!=clean(w,i): bad+=1
H(f'score conditions (len<={maxl}): {bad} violations', bad==0)
H('x1=0', x[1]==0); H('B(K1)y != B(K0)y', mv(B[K(1)],y)!=mv(B[K(0)],y)); H('A(nf)x=0', all(t==0 for t in mv(A[nf],x)))
H('Z y false', not Z(y)); H('Y0=1',Yx(0)==1); H('Y1=1',Yx(1)==1); H('min Y1 Y2=0',min(Yx(1),Yx(2))==0); H('max=1',max(Yx(1),Yx(2))==1)
H('E!=0', any(t!=0 for t in E))
J=lambda w: all(e%2==1 or e==K(c) for e in w)
for w in [[]]+[[e] for e in range(2,8)]:
    H(f'P-word {w}', J(w)==(G(w) and F(w)!=0))
H('F[K0]!=0', F([K(0)])!=0); H('not G[K0]', not G([K(0)])); H('y1!=0', y[1]!=0)
print('ALL HYPOTHESES HOLD' if not fails else 'FAIL: '+'; '.join(fails))

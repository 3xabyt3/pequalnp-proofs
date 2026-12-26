# per-colour exact bad-span rank on an lr3g PARAMS model (layout 62 A211/200 B011/000)
import os,sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sys
from fractions import Fraction as Fr
sys.argv_saved=sys.argv
from span0 import *
def side(p,r,pp):
    N=[[Fr(p[3*i+j]) for j in range(3)] for i in range(3)]; u=[Fr(t) for t in p[9:12]]; v=[Fr(t) for t in p[12:15]]
    M={0:N,1:add(N,outer(u,v))}
    for c in range(3):
        q=p[15+14*c:29+14*c]; F=[row[:] for row in N]; U=u[:]; Wv=v[:]
        for k in range(2):
            a=[Fr(t) for t in q[3*k:3*k+3]]; b=[Fr(t) for t in q[6+3*k:9+3*k]]; h=q[12+k]
            if k<r[c]: F=add(F,outer(a,b))
            if pp[c]<=k<r[c]: U=[U[i]+h*a[i] for i in range(3)]
            if k<pp[c]: Wv=[Wv[i]+h*b[i] for i in range(3)]
        M[2+2*c]=F; M[3+2*c]=add(F,outer(U,Wv))
    return M
def load(f):
    t=open(f).read().split(); i=len(t)-1-t[::-1].index('PARAMS'); return [int(z) for z in t[i+1:i+148]]

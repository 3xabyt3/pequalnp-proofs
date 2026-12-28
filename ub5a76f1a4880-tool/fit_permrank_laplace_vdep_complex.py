#!/usr/bin/env python3
# tool: complex Levenberg-Marquardt fit (heuristic, not proof) of the R_K(5) Laplace-layer system: 4 terms, row 0 = 1, row 1 = d_j
#       (d_a0 = -d_a1), rows 2..4 = T t i j with T t i (i+2) = 1, all 120 sgn equations; optional --vdep c,c,c adds v = (1,v1,v2,0)
#       killing the 6 product vectors of terms 0..2 on those columns (b5a76f1a4880 form). 1/|x| barrier annealed to 0; reports
#       residual and min/max |entry| (residual -> 0 only with entries degenerating = border limit, not a solution).
# in: a0 a1 seeds maxsec [--vdep 1,3,4]   out: per-seed residual lines + best
# by: w2 2026-12-28 (b5a76f1a4880), from w5 scratch ufa04/lsq/clsq.py
import sys, itertools, time, numpy as np
from scipy.optimize import least_squares
a0,a1,seeds,maxs=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
VDEP=list(map(int,sys.argv[sys.argv.index('--vdep')+1].split(','))) if '--vdep' in sys.argv else None
free=[(t,i,j) for t in range(4) for i in range(3) for j in range(5) if j!=i+2]
dcols=[j for j in range(5) if j!=a0]
nT=len(free); nD=4*len(dcols); nV=2 if VDEP else 0; n=nT+nD+nV
def sgn(q):
    s=1
    for x in range(len(q)):
        for y in range(x+1,len(q)):
            if q[x]>q[y]: s=-s
    return s
perms=list(itertools.permutations(range(5))); S=np.array([sgn(p) for p in perms])
vp=list(itertools.permutations(VDEP)) if VDEP else []
def unpack(z):
    c=z[:n]+1j*z[n:]
    T=np.ones((4,3,5),complex)
    for k,(t,i,j) in enumerate(free): T[t,i,j]=c[k]
    D=np.zeros((5,4),complex)
    for k,j in enumerate(dcols): D[j]=c[nT+4*k:nT+4*k+4]
    D[a0]=-D[a1]
    V=np.array([1,c[nT+nD],c[nT+nD+1]]) if VDEP else None
    return T,D,V,c
def res(z,W):
    T,D,V,c=unpack(z)
    r=[sum(D[p[1],t]*T[t,0,p[2]]*T[t,1,p[3]]*T[t,2,p[4]] for t in range(4)) for p in perms]-S
    if VDEP: r=np.concatenate([r,[sum(V[t]*T[t,0,q[0]]*T[t,1,q[1]]*T[t,2,q[2]] for t in range(3)) for q in vp]])
    b=W/np.abs(c)
    return np.concatenate([r.real,r.imag,b])
ne=120+len(vp)
rng=np.random.default_rng(1); t0=time.time(); best=None
for s in range(seeds):
    if time.time()-t0>maxs: break
    z=rng.normal(size=2*n)
    for W in (0.1,0.01,0.001,0.0):
        r=least_squares(res,z,args=(W,),method='lm' if W==0 else 'trf',max_nfev=3000); z=r.x
    T,D,V,c=unpack(z); rr=np.linalg.norm(res(z,0.0)[:2*ne])
    print(f'seed {s} resid {rr:.3e} min|x| {np.abs(c).min():.3e} max|x| {np.abs(c).max():.3e}',flush=True)
    if best is None or rr<best[0]: best=(rr,s)
print('best',best)

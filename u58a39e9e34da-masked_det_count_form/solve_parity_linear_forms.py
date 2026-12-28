#!/usr/bin/env python3
# tool: exact XOR-SAT for t(n) = least number of GF(2) linear forms <B_w, P_sigma> of the permutation matrix that determine the parity of sigma (every even/odd pair split by some form); t(n) <= R_pm(n) <= 2^t(n) (sign-type terms (-1)^|sigma cap B| of masked-det s=2); t(3) = t(4) = 2
# in: n t TIMELIMIT_S   out: 'SAT n t recheck True <masks>' | 'UNSAT n t' | 'UNKNOWN n t'
# by: w2 2026-12-28 (58a39e9e34da)
import sys, itertools, threading
from pysat.solvers import Solver
n,t,TL=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3])
P=list(itertools.permutations(range(n))); par=[sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j])&1 for p in P]
cells=lambda p:{p[i]*n+i for i in range(n)}
nv=[t*n*n]; X=lambda w,c: w*n*n+c+1
def new(): nv[0]+=1; return nv[0]
cls=[]
def xor(lits):  # returns y <-> XOR(lits)
    y=lits[0]
    for x in lits[1:]:
        z=new(); cls.extend([[-z,y,x],[-z,-y,-x],[z,-y,x],[z,y,-x]]); y=z
    return y
ev=[p for p,q in zip(P,par) if q==0]; od=[p for p,q in zip(P,par) if q==1]
for s in ev:
    for u in od:
        D=sorted(cells(s)^cells(u)); cls.append([xor([X(w,c) for c in D]) for w in range(t)])
S=Solver(name='cadical153',bootstrap_with=cls); tm=threading.Timer(TL,lambda:S.interrupt()); tm.start()
r=S.solve_limited(expect_interrupt=True); tm.cancel()
if r is None: print('UNKNOWN',n,t)
elif not r: print('UNSAT',n,t,'=> t(n) >',t)
else:
    M=set(l for l in S.get_model() if l>0); B=[[1 if X(w,c) in M else 0 for c in range(n*n)] for w in range(t)]
    f=lambda p:tuple(sum(B[w][c] for c in cells(p))%2 for w in range(t))
    ok=not (set(map(f,ev)) & set(map(f,od)))
    print('SAT',n,t,'recheck',ok,' '.join(''.join(map(str,b)) for b in B))

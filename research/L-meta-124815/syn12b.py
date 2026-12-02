"""Exact synthesis CNF: represent a 6x6 table on its 36 promised inputs (one left wire u, one right wire 6+v on).
Gates: binary AND/OR reading l<r, or (nots=1) at most one 1-input NOT (may be the output). Output = last gate.
Symmetry breaking: every non-output gate is read; no two gates identical; consecutive gates g,g+1 where g+1 does
not read g are in non-decreasing (l, r, op) order (standard for straight-line programs).
usage: syn12b.py TABLE s nots out.cnf"""
import sys, pickle
N=int(sys.argv[1]); s=int(sys.argv[2]); nots=int(sys.argv[3]); fn=sys.argv[4]; n=12
rows=[(u,v) for u in range(6) for v in range(6)]; tgt=[(N>>(6*u+v))&1 for u,v in rows]
nv=[0]; cl=[]
def new(): nv[0]+=1; return nv[0]
def amo(vs):
    prev=None
    for v in vs:
        t=new(); cl.append([-v,t])
        if prev is not None: cl.append([-prev,t]); cl.append([-v,-prev])
        prev=t
def eo(vs): cl.append(list(vs)); amo(vs)
L=[];R=[];OP=[];NT=[]
for g in range(s):
    W=n+g
    L.append([new() for _ in range(W)]); R.append([new() for _ in range(W)]); OP.append(new()); eo(L[g]); eo(R[g])
    NT.append(new() if nots else None)
    for a in range(W):
        for b in range(a+1): cl.append(([NT[g]] if nots else [])+[-L[g][a],-R[g][b]])
    if nots: cl.append([-NT[g],R[g][0]]); cl.append([-NT[g],-OP[g]])   # NOT: R fixed to wire 0, op fixed
if nots: amo(NT)
for g in range(s-1):
    cl.append([L[h][n+g] for h in range(g+1,s)]+[R[h][n+g] for h in range(g+1,s)])
# no two identical gates
for g in range(s):
    for h in range(g+1,s):
        for a in range(n+g):
            for b in range(a+1,n+g):
                cl.append([-L[g][a],-R[g][b],-L[h][a],-R[h][b],OP[g],-OP[h]] if False else [-L[g][a],-R[g][b],-L[h][a],-R[h][b],-OP[g],-OP[h]])
                cl.append([-L[g][a],-R[g][b],-L[h][a],-R[h][b],OP[g],OP[h]])
# ordering of consecutive independent gates: if g+1 does not read g then key(g) <= key(g+1), key=(r,l,op)
def le_vec(X,Y,W,cond):
    # one-hot X (len W) and Y (len W'>=W): index(X) <= index(Y) unless cond literals hold
    for a in range(W):
        for b in range(a):
            cl.append(cond+[-X[a],-Y[b]])
for g in range(s-1):
    h=g+1; W=n+g
    rd=[L[h][n+g],R[h][n+g]]
    # R_g <= R_h
    le_vec(R[g],R[h],W,rd)
    # if R equal then L_g <= L_h
    for r in range(W):
        for a in range(W):
            for b in range(a):
                cl.append(rd+[-R[g][r],-R[h][r],-L[g][a],-L[h][b]])
    # if R and L equal then OP_g <= OP_h (and-before-or): forbid OP_g=OR(false) & OP_h=AND(true)? encode op order AND(1) first
    for r in range(W):
        for a in range(r):
            cl.append(rd+[-R[g][r],-R[h][r],-L[g][a],-L[h][a],OP[g],-OP[h]])
for (u,v),t in zip(rows,tgt):
    inp=[1 if (w==u or w==6+v) else 0 for w in range(n)]
    val=[new() for _ in range(s)]
    def wv(w): return ('c',inp[w]) if w<n else ('v',val[w-n])
    for g in range(s):
        z=val[g]
        for a in range(n+g):
            for b in range(a+1,n+g):
                A=wv(a);B=wv(b)
                for av in (0,1):
                    for bv in (0,1):
                        for op in (0,1):
                            out=(av&bv) if op else (av|bv)
                            c=[-L[g][a],-R[g][b],(-OP[g] if op else OP[g])]+([NT[g]] if nots else [])
                            ok=True
                            for X,xv in ((A,av),(B,bv)):
                                if X[0]=='c':
                                    if X[1]!=xv: ok=False
                                else: c.append(-X[1] if xv else X[1])
                            if not ok: continue
                            c.append(z if out else -z); cl.append(c)
        if nots:
            for a in range(n+g):
                A=wv(a)
                for av in (0,1):
                    c=[-NT[g],-L[g][a]]
                    if A[0]=='c':
                        if A[1]!=av: continue
                    else: c.append(-A[1] if av else A[1])
                    c.append(-z if av else z); cl.append(c)
    cl.append([val[s-1]] if t else [-val[s-1]])
with open(fn,'w') as f:
    f.write(f"p cnf {nv[0]} {len(cl)}\n"); f.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
pickle.dump((n,L,R,OP,NT,N),open(fn+'.map','wb'))
print(fn,nv[0],len(cl))

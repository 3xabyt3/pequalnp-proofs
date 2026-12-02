"""Exact synthesis CNF for representing the 6x6 table of L-meta-124699 on its 36 promised inputs.
Wires 0..5 = left vertices, 6..11 = right vertices; row (u,v) has exactly wires u and 6+v on.
Gates: binary AND/OR reading l<r, or (nots>=1) a NOT reading one wire; at most one NOT (it may be the output); output = last gate.
usage: syn12.py s nots out.cnf"""
import sys, pickle
N=int(sys.argv[1]); s=int(sys.argv[2]); nots=int(sys.argv[3]); fn=sys.argv[4]
n=12
rows=[(u,v) for u in range(6) for v in range(6)]
tgt=[(N>>(6*u+v))&1 for u,v in rows]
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
        for b in range(a+1):
            cl.append(([NT[g]] if nots else [])+[-L[g][a],-R[g][b]])
    if nots: cl.append([-NT[g],R[g][0]])
if nots:
    amo(NT)
# every gate read (valid WLOG for a minimum circuit whose output is the last gate)
for g in range(s-1):
    cl.append([L[h][n+g] for h in range(g+1,s)]+[R[h][n+g] for h in range(g+1,s)])
for (u,v),t in zip(rows,tgt):
    inp=[1 if (w==u or w==6+v) else 0 for w in range(n)]
    val=[new() for _ in range(s)]
    def wv(w): return ('c',inp[w]) if w<n else ('v',val[w-n])
    for g in range(s):
        z=val[g]
        for a in range(n+g):
            for b in range(a+1,n+g):
                A=wv(a);B=wv(b)
                # AND (OP true) / OR (OP false), only if not a NOT gate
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
pickle.dump((n,L,R,OP,NT),open(fn+'.map','wb'))
print(fn,nv[0],len(cl))

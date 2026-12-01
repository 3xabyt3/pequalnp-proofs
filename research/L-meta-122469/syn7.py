"""Exact synthesis for the edge function of G-3 of L-meta-122469 on 7 inputs (vertices 0,1,2,4,5,6,7 -> wires 0..6).
Gates: binary AND/OR reading l<r, or (if nots>0) a NOT gate reading one wire. Output = last gate.
usage: syn7.py s nots rows out.cnf    rows = 'crit' (edges + maximal independent sets) or 'all' (128).
nots=0: AND/OR only, no every-gate-read (SAT monotone in s). nots=1: exactly one NOT, every gate read, NOT not output."""
import sys, itertools as it, pickle
s=int(sys.argv[1]); nots=int(sys.argv[2]); rowsel=sys.argv[3]; fn=sys.argv[4]
V=[0,1,2,4,5,6,7]; idx={v:i for i,v in enumerate(V)}
E0=[(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(4,6),(5,6),(0,7),(2,7),(4,7),(5,7),(6,7)]
E=[(idx[a],idx[b]) for a,b in E0]; n=7
f=lambda r: int(any(r>>a&1 and r>>b&1 for a,b in E))
if rowsel=='all': rows=list(range(128))
else:
    ones=[(1<<a)|(1<<b) for a,b in E]
    ind=[r for r in range(128) if not f(r)]
    mis=[r for r in ind if all(f(r|1<<i) for i in range(n) if not r>>i&1)]
    rows=ones+mis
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
    if nots:  # a NOT gate reads L only; fix R to wire 0 to kill freedom
        cl.append([-NT[g],R[g][0]])
if nots:
    cl.append(list(NT)); amo(NT); cl.append([-NT[s-1]])
    for g in range(s-1):  # every gate read
        cl.append([L[h][n+g] for h in range(g+1,s)]+[R[h][n+g] for h in range(g+1,s)])
for r in rows:
    val=[new() for _ in range(s)]
    lit=lambda w,p: ((r>>w&1)==p) if w<n else (val[w-n] if p else -val[w-n])
    def add(c):
        o=[]
        for l in c:
            if l is True: return
            if l is False: continue
            o.append(l)
        cl.append(o)
    for g in range(s):
        a=new(); b=new()
        for w in range(n+g):
            add([-L[g][w],lit(w,True),-a]); add([-L[g][w],lit(w,False),a])
            add([-R[g][w],lit(w,True),-b]); add([-R[g][w],lit(w,False),b])
        v=val[g]; o=OP[g]
        bin_=[[-o,-v,a],[-o,-v,b],[-o,v,-a,-b],[o,v,-a],[o,v,-b],[o,-v,a,b]]
        if nots:
            t=NT[g]; cl.extend([[t]+c for c in bin_]); cl.extend([[-t,v,a],[-t,-v,-a]])
        else: cl.extend(bin_)
    cl.append([val[s-1]] if f(r) else [-val[s-1]])
open(fn,'w').write(f"p cnf {nv[0]} {len(cl)}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
pickle.dump((n,L,R,OP,NT),open(fn+'.map','wb'))
print(len(rows),'rows',nv[0],'vars',len(cl),'clauses')

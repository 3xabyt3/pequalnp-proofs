"""Exact monotone (AND2/OR2) synthesis of HAM_6 stage 2 on the 15 syntheme wires.
Rows: 1 on the 60 disjoint syntheme pairs, 0 on the 15 syntheme triples through one edge.
Gate g: left input l (one-hot), right input r (one-hot), l < r, op bit (true = AND).
Output = last gate; every other gate is read; if gate g+1 does not read gate g then
r(g) <= r(g+1). usage: gen_m.py s out.cnf  (out.cnf.map: right-input selectors, keyed (g,'r',j,j);
out.cnf.vars: pickle of (L, R, OP) dicts for decoding)"""
import sys, pickle, itertools as it
s=int(sys.argv[1]); out=sys.argv[2]
V=range(6); E=list(it.combinations(V,2)); eid={e:i for i,e in enumerate(E)}
PM=[]
def pm(rest,cur):
    if not rest: PM.append(frozenset(cur)); return
    a=rest[0]
    for b in rest[1:]: pm([x for x in rest if x not in (a,b)],cur+[eid[(a,b)]])
pm(list(V),[])
n=15; W=n+s
pos=[(i,j) for i in range(n) for j in range(i+1,n) if not PM[i]&PM[j]]
neg=[tuple(i for i in range(n) if e in PM[i]) for e in range(15)]
rows=[(set(p),1) for p in pos]+[(set(t),0) for t in neg]
nv=[0]; cl=[]
def new(): nv[0]+=1; return nv[0]
def eo(vs):
    cl.append(list(vs)); prev=None
    for v in vs:
        t=new(); cl.append([-v,t])
        if prev is not None: cl.append([-prev,t]); cl.append([-v,-prev])
        prev=t
L={};R={};OP={};jge={}
for g in range(n,W):
    for i in range(g-1): L[g,i]=new()
    for j in range(1,g): R[g,j]=new()
    OP[g]=new()
    eo([L[g,i] for i in range(g-1)]); eo([R[g,j] for j in range(1,g)])
    for i in range(g-1):
        for j in range(1,i+1): cl.append([-L[g,i],-R[g,j]])
    for t in range(2,g):
        y=new(); jge[g,t]=y
        hi=[R[g,j] for j in range(t,g)]
        for v in hi: cl.append([-v,y])
        cl.append([-y]+hi)
for g in range(n,W-1):
    cl.append([L[h,g] for h in range(g+1,W) if (h,g) in L]+[R[h,g] for h in range(g+1,W)])
    for j in range(1,g):
        if (g,j+1) in jge: cl.append([-R[g+1,j],-jge[g,j+1]])
for x,y in rows:
    val={g:new() for g in range(n,W)}
    def lit(w,p):
        if w<n: return (w in x)==p
        return val[w] if p else -val[w]
    def add(c):
        r=[]
        for l in c:
            if l is True: return
            if l is False: continue
            r.append(l)
        cl.append(r)
    for g in range(n,W):
        a=new(); b=new()
        for i in range(g-1):
            add([-L[g,i],lit(i,True),-a]); add([-L[g,i],lit(i,False),a])
        for j in range(1,g):
            add([-R[g,j],lit(j,True),-b]); add([-R[g,j],lit(j,False),b])
        o=OP[g]; v=val[g]
        cl += [[-o,-v,a],[-o,-v,b],[-o,v,-a,-b],[o,v,-a],[o,v,-b],[o,-v,a,b]]
    cl.append([val[W-1] if y else -val[W-1]])
with open(out,'w') as f:
    f.write(f"p cnf {nv[0]} {len(cl)}\n")
    for c in cl: f.write(" ".join(map(str,c))+" 0\n")
pickle.dump({(g,'r',j,j):v for (g,j),v in R.items()},open(out+'.map','wb'))
pickle.dump((L,R,OP),open(out+'.vars','wb'))

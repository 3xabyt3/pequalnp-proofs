"""Exact AND2/OR2 synthesis of the merged table A' of L-meta-80329 (6 rows x 5 columns, 30 one-row-one-column rows).
A' is the 6x6 table 11534680834 with column 5 dropped (it equals column 0). Inputs: rows = wires 0..5, columns 0..4 = wires 6..10.
Gate g: left l (one-hot), right r (one-hot), l < r, op bit (true=AND). Output = last gate; every other gate is read;
if gate g+1 does not read gate g then r(g) <= r(g+1).  usage: genA.py s out.cnf  (writes out.cnf, out.cnf.vars)"""
import sys, pickle
s=int(sys.argv[1]); out=sys.argv[2]
MASK=11534680834
n=11; W=n+s
rows=[((u,6+v),MASK>>(6*u+v)&1) for u in range(6) for v in range(5)]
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

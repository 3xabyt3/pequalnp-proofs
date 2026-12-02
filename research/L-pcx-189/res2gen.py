"""SAT encoding of a Res(2) refutation of PHP(4,3): 22 axioms first, D derived lines, the last one empty.
vocab: narrow = 24 literals + 18 same-hole negative pairs; mid = narrow + positive pairs (same hole, or different
pigeon and different hole); full = all 264 consistent two-literal terms.
Rules: cut on any vocab term T (C holds T, D holds the singleton negation of each literal of T;
R = C - {T}  ∪  D - negations), and-intro of singletons {a} in C and {b} in D with {a,b} in vocab
(R = C - {a}  ∪  D - {b}  ∪ {{a,b}}). Same set semantics as Defs/ProofComplexityResK.lean.
usage: res2gen.py D vocab out.cnf"""
import sys, os, itertools as it, pickle
D=int(sys.argv[1]); vocab=sys.argv[2]; fn=sys.argv[3]
P=[(i,h) for i in range(4) for h in range(3)]
lits=[(v,b) for v in P for b in (True,False)]
def inv(a,b):
    (i,h),s=a; (j,g),t=b
    if (i,h)==(j,g): return False
    if vocab=='full': return True
    if not s and not t and h==g: return True
    if vocab=='mid' and s and t and (h==g or i!=j): return True
    return False
terms=[frozenset([l]) for l in lits]+[frozenset([a,b]) for a,b in it.combinations(lits,2) if inv(a,b)]
T=len(terms); tid={t:k for k,t in enumerate(terms)}
neg=lambda l:(l[0],not l[1]); sg=lambda l:tid[frozenset([l])]
ax=[[frozenset([((i,h),True)]) for h in range(3)] for i in range(4)]
ax+=[[frozenset([((i,h),False)]),frozenset([((j,h),False)])] for h in range(3) for i,j in it.combinations(range(4),2)]
A=len(ax); N=A+D
nv=[0]; cl=[]
def new(): nv[0]+=1; return nv[0]
def eo(vs):
    cl.append(list(vs)); prev=None
    for v in vs:
        t=new(); cl.append([-v,t])
        if prev is not None: cl.append([-prev,t]); cl.append([-v,-prev])
        prev=t
X=[[new() for _ in range(T)] for _ in range(N)]
for a in range(A):
    s={tid[t] for t in ax[a]}
    for k in range(T): cl.append([X[a][k]] if k in s else [-X[a][k]])
for k in range(T): cl.append([-X[N-1][k]])
opts=[('cut',t) for t in terms]+[('ai',(a,b)) for t in terms if len(t)==2 for a,b in (sorted(t),sorted(t)[::-1])]
spec=[]
for kind,arg in opts:
    if kind=='cut': spec.append(({tid[arg]},{sg(neg(l)) for l in arg},set()))
    else: a,b=arg; spec.append(({sg(a)},{sg(b)},{tid[frozenset([a,b])]}))
info=[]
for d in range(A,N):
    sc=[new() for _ in range(d)]; sd=[new() for _ in range(d)]; eo(sc); eo(sd)
    C=[new() for _ in range(T)]; Dd=[new() for _ in range(T)]
    for j in range(d):
        for k in range(T):
            cl.append([-sc[j],-X[j][k],C[k]]); cl.append([-sc[j],X[j][k],-C[k]])
            cl.append([-sd[j],-X[j][k],Dd[k]]); cl.append([-sd[j],X[j][k],-Dd[k]])
    sel=[new() for _ in opts]; eo(sel)
    rC=[[] for _ in range(T)]; rD=[[] for _ in range(T)]; ad=[[] for _ in range(T)]
    for v,(tc,td,add) in zip(sel,spec):
        for k in tc: cl.append([-v,C[k]]); rC[k].append(v)
        for k in td: cl.append([-v,Dd[k]]); rD[k].append(v)
        for k in add: ad[k].append(v)
    for k in range(T):
        r=X[d][k]; mC=new(); mD=new(); aK=new()
        for (m,L) in ((mC,rC[k]),(mD,rD[k]),(aK,ad[k])):
            cl.append([-m]+L)
            for v in L: cl.append([-v,m])
        # r <-> aK | (C & ~mC) | (D & ~mD)
        cl.append([-aK,r]); cl.append([-C[k],mC,r]); cl.append([-Dd[k],mD,r])
        cl.append([-r,aK,C[k],Dd[k]]); cl.append([-r,aK,-mC,Dd[k]]); cl.append([-r,aK,C[k],-mD]); cl.append([-r,aK,-mC,-mD])
    info.append((sc,sd,opts,sel))
for j in (range(N-1) if not os.environ.get('NOUSE') else []):
    us=[]
    for idx,d in enumerate(range(A,N)):
        if j<d: us+=[info[idx][0][j],info[idx][1][j]]
    cl.append(us)
with open(fn,'w') as f:
    f.write(f"p cnf {nv[0]} {len(cl)}\n"); f.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
pickle.dump((terms,ax,X,info,A,N),open(fn+'.map','wb'))
print(fn,'terms',T,'vars',nv[0],'clauses',len(cl))

"""SAT encoding: Res(2) refutation of PHP(4,3) with the 22 axioms first and D derived lines, the last empty.
Term vocabulary: 24 single literals + 18 same-hole negative pairs {~p_ih, ~p_jh}.
Rules: cut on a single literal (resolution); cut on a pair {~a,~b} against a line holding {a} and {b};
and-intro of single negative literals {~p_ih} in C and {~p_jh} in D (i!=j) into the pair.
usage: res2enc.py D out.cnf"""
import sys, itertools as it, pickle
D=int(sys.argv[1]); fn=sys.argv[2]
P=[(i,h) for i in range(4) for h in range(3)]
lits=[(v,b) for v in P for b in (True,False)]
terms=[frozenset([l]) for l in lits]
pairs=[frozenset([((i,h),False),((j,h),False)]) for h in range(3) for i,j in it.combinations(range(4),2)]
terms+=pairs; T=len(terms); tid={t:k for k,t in enumerate(terms)}
neg=lambda l:(l[0],not l[1])
ax=[[frozenset([((i,h),True)]) for h in range(3)] for i in range(4)]
ax+=[[frozenset([((i,h),False)]),frozenset([((j,h),False)])] for h in range(3) for i,j in it.combinations(range(4),2)]
A=len(ax); N=A+D
nv=[0]; cl=[]
def new(): nv[0]+=1; return nv[0]
def eo(vs):
    cl.append(list(vs))
    for a,b in it.combinations(vs,2): cl.append([-a,-b])
X=[[new() for _ in range(T)] for _ in range(N)]
for a in range(A):
    s={tid[t] for t in ax[a]}
    for k in range(T): cl.append([X[a][k]] if k in s else [-X[a][k]])
for k in range(T): cl.append([-X[N-1][k]])
# rule kinds per derived line: 0 cut-literal, 1 cut-pair, 2 and-intro
info=[]
for d in range(A,N):
    sc=[new() for _ in range(d)]; sd=[new() for _ in range(d)]; eo(sc); eo(sd)
    C=[new() for _ in range(T)]; Dd=[new() for _ in range(T)]
    for j in range(d):
        for k in range(T):
            cl.append([-sc[j],-X[j][k],C[k]]); cl.append([-sc[j],X[j][k],-C[k]])
            cl.append([-sd[j],-X[j][k],Dd[k]]); cl.append([-sd[j],X[j][k],-Dd[k]])
    # pivot choices
    opts=[]
    for l in lits:  # cut on {l}: {l} in C, {~l} in D; R = C - {l}  ∪  D - {~l}
        opts.append(('cl',l))
    for p in pairs:
        opts.append(('cp',p))
    for p in pairs:  # and-intro: T1={a} in C, T2={b} in D, a,b the two literals (ordered both ways)
        a,b=sorted(p); opts.append(('ai',(a,b))); opts.append(('ai',(b,a)))
    sel=[new() for _ in opts]; eo(sel)
    for o,v in zip(opts,sel):
        kind,arg=o
        if kind=='cl':
            tc={tid[frozenset([arg])]}; td={tid[frozenset([neg(arg)])]}; add=set()
        elif kind=='cp':
            tc={tid[arg]}; td={tid[frozenset([neg(l)]) ] for l in arg}; add=set()
        else:
            a,b=arg; tc={tid[frozenset([a])]}; td={tid[frozenset([b])]}; add={tid[frozenset([a,b])]}
        for k in tc: cl.append([-v,C[k]])
        for k in td: cl.append([-v,Dd[k]])
        for k in range(T):
            r=X[d][k]
            if k in add: cl.append([-v,r]); continue
            ci = k not in tc; di = k not in td
            # r <-> (ci & C[k]) | (di & D[k])
            lhs=[]
            if ci: lhs.append(C[k])
            if di: lhs.append(Dd[k])
            if not lhs: cl.append([-v,-r]); continue
            cl.append([-v,-r]+lhs)
            for x in lhs: cl.append([-v,-x,r])
    info.append((sc,sd,opts,sel))
# every non-final line is used as a parent of some later line (prunes junk)
for j in range(N-1):
    us=[]
    for idx,d in enumerate(range(A,N)):
        if j<d: us+= [info[idx][0][j], info[idx][1][j]]
    cl.append(us)
with open(fn,'w') as f:
    f.write(f"p cnf {nv[0]} {len(cl)}\n"); f.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
pickle.dump((terms,ax,X,info,A,N),open(fn+'.map','wb'))
print(fn,nv[0],len(cl))

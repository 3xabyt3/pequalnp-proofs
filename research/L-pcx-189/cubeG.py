"""Cubes for a res2gen instance: the final empty line is a cut; fix its term to one representative of each orbit
under pigeon x hole permutations, and split on the final line's first parent. usage: cubeG.py in.cnf dir"""
import sys,pickle,os,itertools as it
f,d=sys.argv[1],sys.argv[2]; os.makedirs(d,exist_ok=True)
terms,ax,X,info,A,N=pickle.load(open(f+'.map','rb'))
sc,sd,opts,sel=info[-1]
def canon(t):
    return min(tuple(sorted(((p[i],q[h]),b) for (i,h),b in t)) for p in it.permutations(range(4)) for q in it.permutations(range(3)))
seen={}; pick=[]
for o,v in zip(opts,sel):
    if o[0]!='cut': continue
    c=canon(o[1])
    if c not in seen: seen[c]=v; pick.append((len(pick),v))
head,body=open(f).read().split('\n',1); _,_,nv,nc=head.split(); k=0
for nm,v in pick:
    for j in range(A,N-1):
        open(f'{d}/c_{nm}_{j}.cnf','w').write(f"p cnf {nv} {int(nc)+2}\n{v} 0\n{sc[j]} 0\n"+body); k+=1
print(k,'cubes',len(pick),'final-term orbits')

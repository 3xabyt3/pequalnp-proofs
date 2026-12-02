"""Cubes for a res2enc instance: fix the final step by symmetry (cut on literal p00, or cut on pair {~p00,~p10})
and split on the final line's first parent. usage: cubeR.py in.cnf dir"""
import sys,pickle,os
f,d=sys.argv[1],sys.argv[2]; os.makedirs(d,exist_ok=True)
terms,ax,X,info,A,N=pickle.load(open(f+'.map','rb'))
sc,sd,opts,sel=info[-1]
pick=[]
for o,v in zip(opts,sel):
    if o[0]=='cl' and o[1]==((0,0),True): pick.append(('lit',v))
    if o[0]=='cp' and o[1]==frozenset([((0,0),False),((1,0),False)]): pick.append(('pair',v))
head,body=open(f).read().split('\n',1); _,_,nv,nc=head.split(); k=0
for nm,v in pick:
    for j in range(A,N-1):
        open(f'{d}/c_{nm}_{j}.cnf','w').write(f"p cnf {nv} {int(nc)+2}\n{v} 0\n{sc[j]} 0\n"+body); k+=1
print(k,'cubes')

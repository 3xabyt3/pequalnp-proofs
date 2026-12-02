"""Cubes for a syn12b instance: first gate (AND/OR on inputs a<b, or NOT of input a) x output gate kind (AND/OR/NOT).
usage: cube12b.py in.cnf dir"""
import sys,pickle,os
f,d=sys.argv[1],sys.argv[2]; os.makedirs(d,exist_ok=True)
n,L,R,OP,NT,N=pickle.load(open(f+'.map','rb')); s=len(L)
head,body=open(f).read().split('\n',1); _,_,nv,nc=head.split(); k=0
first=[]
for a in range(n):
    for b in range(a+1,n):
        for o,nm in ((OP[0],'and'),(-OP[0],'or')):
            first.append((f"{a}_{b}_{nm}",[L[0][a],R[0][b],o]+([-NT[0]] if NT[0] else [])))
if NT[0]:
    for a in range(n): first.append((f"not{a}",[NT[0],L[0][a]]))
outs=[('oand',[OP[s-1]]+([-NT[s-1]] if NT[s-1] else [])),('oor',[-OP[s-1]]+([-NT[s-1]] if NT[s-1] else []))]
if NT[s-1]: outs.append(('onot',[NT[s-1]]))
for fn_,fu in first:
    for on,ou in outs:
        us=fu+ou
        open(f'{d}/c_{fn_}_{on}.cnf','w').write(f"p cnf {nv} {int(nc)+len(us)}\n"+''.join(f"{u} 0\n" for u in us)+body); k+=1
print(k,'cubes')

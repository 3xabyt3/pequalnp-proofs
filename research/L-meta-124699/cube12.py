"""Split a syn12 instance on its first gate (and, for nots=1, also allow first gate = NOT x). usage: cube7.py in.cnf dir"""
import sys,pickle,os
f,d=sys.argv[1],sys.argv[2]; os.makedirs(d,exist_ok=True)
n,L,R,OP,NT=pickle.load(open(f+'.map','rb'))
head,body=open(f).read().split('\n',1); _,_,nv,nc=head.split(); k=0
def w(name,us):
    global k
    open(f'{d}/{name}.cnf','w').write(f"p cnf {nv} {int(nc)+len(us)}\n"+''.join(f"{u} 0\n" for u in us)+body); k+=1
for a in range(n):
    for b in range(a+1,n):
        for o,nm in ((OP[0],'and'),(-OP[0],'or')):
            w(f"c_{a}_{b}_{nm}",[L[0][a],R[0][b],o]+([-NT[0]] if NT[0] else []))
if NT[0]:
    for a in range(n): w(f'c_not_{a}',[NT[0],L[0][a]])
print(k,'cubes')

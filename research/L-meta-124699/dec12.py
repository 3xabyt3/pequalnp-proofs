"""Decode a model of a syn12 instance and check it on the 36 rows. usage: dec12.py inst.cnf model"""
import sys,pickle
n,L,R,OP,NT=pickle.load(open(sys.argv[1]+'.map','rb'))
m=set(int(t) for l in open(sys.argv[2]) if l.startswith('v') for t in l.split()[1:] if int(t)>0)
N=2307936689; C=[]
for g in range(len(L)):
    a=[i for i,x in enumerate(L[g]) if x in m][0]; b=[i for i,x in enumerate(R[g]) if x in m][0]
    if NT[g] and NT[g] in m: C.append(('NOT',a))
    else: C.append(('AND' if OP[g] in m else 'OR',a,b))
ok=True
for u in range(6):
    for v in range(6):
        w=[1 if (i==u or i==6+v) else 0 for i in range(n)]
        for c in C: w.append(1-w[c[1]] if c[0]=='NOT' else (w[c[1]]&w[c[2]] if c[0]=='AND' else w[c[1]]|w[c[2]]))
        ok&= w[-1]==(N>>(6*u+v))&1
print(len(C),'gates', 'OK' if ok else 'FAIL', C)

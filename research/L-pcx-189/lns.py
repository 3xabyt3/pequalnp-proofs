"""Neighbourhood search instance: from a res2gen instance with D derived lines, fix derived lines 22..22+p-1 to the
known proof's lines 22..22+p-1 (src/p51.lean); the rest are free. usage: lns.py inst.cnf p out.cnf"""
import sys,pickle,re
terms,ax,X,info,A,N=pickle.load(open(sys.argv[1]+'.map','rb')); p=int(sys.argv[2])
src=open('src/p51.lean').read(); L={}
for m in re.finditer(r'def l(\d+) : KLine V := (.*)',src):
    n=int(m.group(1)); ts=[]
    for t in re.findall(r'\(\{([^}]*)\} : KTerm V\)',m.group(2)):
        ts.append(frozenset(((int(a),int(b)),c=='true') for a,b,c in re.findall(r'\(\((\d), (\d)\), (true|false)\)',t)))
    L[n]=set(ts)
tid={t:k for k,t in enumerate(terms)}; units=[]
for n in range(A,A+p):
    s={tid[t] for t in L[n]}; units+=[X[n][k] if k in s else -X[n][k] for k in range(len(terms))]
head,body=open(sys.argv[1]).read().split('\n',1); _,_,nv,nc=head.split()
open(sys.argv[3],'w').write(f"p cnf {nv} {int(nc)+len(units)}\n"+''.join(f"{u} 0\n" for u in units)+body)

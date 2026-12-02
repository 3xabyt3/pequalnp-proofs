"""Fix every line of an encoder instance to the known 51-line proof (src/p51.lean) and write a plugged CNF.
usage: plug.py inst.cnf out.cnf   (works for res2enc and res2gen maps)"""
import sys,pickle,re
terms,ax,X,info,A,N=pickle.load(open(sys.argv[1]+'.map','rb'))
src=open('src/p51.lean').read(); L={}
for m in re.finditer(r'def l(\d+) : KLine V := (.*)',src):
    n=int(m.group(1)); body=m.group(2); ts=[]
    for t in re.findall(r'\(\{([^}]*)\} : KTerm V\)',body):
        ts.append(frozenset(((int(a),int(b)),c=='true') for a,b,c in re.findall(r'\(\((\d), (\d)\), (true|false)\)',t)))
    L[n]=set(ts)
tid={t:k for k,t in enumerate(terms)}
assert len(L)==N, (len(L),N)
# axioms in the proof may be ordered differently from ours: check the set of axiom lines matches
ours=[set(a) for a in ax]
assert sorted(map(sorted,[sorted(map(sorted,x)) for x in ours]))==sorted(map(sorted,[sorted(map(sorted,L[i])) for i in range(A)])), 'axiom order differs'
units=[]
perm={}
for i in range(A):
    j=[k for k in range(A) if ours[k]==L[i]][0]; perm[i]=j
for n in range(A,N):
    for t in L[n]: assert t in tid, ('term not in vocab',n,t)
    s={tid[t] for t in L[n]}
    units+=[X[n][k] if k in s else -X[n][k] for k in range(len(terms))]
head,body=open(sys.argv[1]).read().split('\n',1); _,_,nv,nc=head.split()
open(sys.argv[2],'w').write(f"p cnf {nv} {int(nc)+len(units)}\n"+''.join(f"{u} 0\n" for u in units)+body)
print('plugged',len(units),'units; parents reference proof line numbers, axiom map',perm)

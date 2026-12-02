"""Neighbourhood search instances: fix the first p gates of a known circuit (in a random topological order) and ask
syn12old (no ordering symmetry breaking) for a circuit of size s_known-1 that extends that prefix.
usage: lns12.py circuit.py nots n_orders p_lo p_hi outdir seed   (circuit.py defines C = [(name, op, a, b), ...])"""
import sys, random, subprocess, pickle, os
spec=open(sys.argv[1]).read(); env={}; exec(spec,env); C=env['C']
nots=int(sys.argv[2]); K=int(sys.argv[3]); plo,phi=int(sys.argv[4]),int(sys.argv[5]); out=sys.argv[6]; random.seed(int(sys.argv[7]))
os.makedirs(out,exist_ok=True); N=6878070434; s=len(C)-1
base=f'{out}/base.cnf'
subprocess.run(['python3','syn12old.py',str(N),str(s),str(nots),base],check=True,capture_output=True)
n,L,R,OP,NT=pickle.load(open(base+'.map','rb'))
head,body=open(base).read().split('\n',1); _,_,nv,nc=head.split()
deps={g:[x for x in (a,b) if not x.startswith(('x','y'))] for g,op,a,b in C}
out_name=C[-1][0]; seen=set(); k=0
for t in range(K*5):
    if k>=K*(phi-plo+1): break
    order=[]; done=set(); rest=[c for c in C]
    while rest:
        ready=[c for c in rest if all(d in done for d in deps[c[0]]) and (c[0]!=out_name or len(rest)==1)]
        c=random.choice(ready); order.append(c); done.add(c[0]); rest.remove(c)
    key=tuple(c[0] for c in order)
    if key in seen: continue
    seen.add(key)
    pos={c[0]:i for i,c in enumerate(order)}
    def wire(x): return int(x[1:]) if x[0]=='x' else (6+int(x[1:]) if x[0]=='y' else n+pos[x])
    for p in range(plo,phi+1):
        us=[]
        for g in range(p):
            name,op,a,b=order[g]
            if op=='NOT':
                us+=[L[g][wire(a)],R[g][0],NT[g]]
            else:
                l,r=sorted((wire(a),wire(b))); us+=[L[g][l],R[g][r],OP[g] if op=='AND' else -OP[g]]+([-NT[g]] if NT[g] else [])
        f=f'{out}/o{t}_p{p}.cnf'
        open(f,'w').write(f"p cnf {nv} {int(nc)+len(us)}\n"+''.join(f"{u} 0\n" for u in us)+body); k+=1
os.remove(base)
print(k,'instances; target size',s)

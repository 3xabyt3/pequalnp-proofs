"""Refine surviving first-gate cubes of a{s}.cnf on the second gate (wire 12).
usage: cubes2.py s survivors.txt outdir   (survivors.txt: lines like cub14/c_5_9_and.cnf)"""
import sys, pickle, os, re
s=int(sys.argv[1]); base=f'a{s}.cnf'; d=sys.argv[3]; os.makedirs(d,exist_ok=True); n=11; g2=n+1
L,R,OP=pickle.load(open(base+'.vars','rb'))
head,body=open(base).read().split('\n',1); _,_,nv,nc=head.split()
k=0
for line in open(sys.argv[2]):
    m=re.search(r'c_(\d+)_(\d+)_(and|or)',line)
    if not m: continue
    i,j,op=int(m[1]),int(m[2]),m[3]
    u=[L[n,i],R[n,j],OP[n] if op=='and' else -OP[n]]
    for (g,a),lv in L.items():
        if g!=g2: continue
        for (h,b),rv in R.items():
            if h!=g2 or b<=a: continue
            for o in (OP[g2],-OP[g2]):
                us=u+[lv,rv,o]
                with open(f'{d}/c_{i}_{j}_{op}__{a}_{b}_{"and" if o>0 else "or"}.cnf','w') as f:
                    f.write(f"p cnf {nv} {int(nc)+len(us)}\n"+''.join(f"{x} 0\n" for x in us)+body)
                k+=1
print(k,'cubes')

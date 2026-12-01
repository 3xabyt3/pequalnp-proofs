"""Split an encoding from genA.py by the first gate (wire n): its left input, right input and op. Writes dir/c_L_R_op.cnf."""
import sys, pickle, os
s=int(sys.argv[1]); base=f'a{s}.cnf'; d=f'cub{s}'; os.makedirs(d,exist_ok=True); n=11
L,R,OP=pickle.load(open(base+'.vars','rb'))
head,*body=open(base).read().split('\n',1); _,_,nv,nc=head.split(); body=body[0]
k=0
for (g,i),lv in L.items():
    if g!=n: continue
    for (h,j),rv in R.items():
        if h!=n or j<=i: continue
        for o in (OP[n],-OP[n]):
            with open(f'{d}/c_{i}_{j}_{"and" if o>0 else "or"}.cnf','w') as f:
                f.write(f"p cnf {nv} {int(nc)+3}\n{lv} 0\n{rv} 0\n{o} 0\n"+body)
            k+=1
print(k,'cubes')

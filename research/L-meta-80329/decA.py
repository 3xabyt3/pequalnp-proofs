"""Decode a model of a{s}.cnf (or a cube of it): circuit on A' (rows 0..5, merged cols 0..4 = wires 6..10),
check on its 30 rows, lift to the original 6x6 (wires 0..11, col5 = wire 11) by adding g12=OR(x6,x11), check on 36 rows."""
import sys,pickle
# usage: decA.py cube.cnf model.out a{s}.cnf.vars
vars_=sys.argv[3]
L,R,OP=pickle.load(open(vars_,'rb'))
tv={int(t) for l in open(sys.argv[2]) if l.startswith('v') for t in l.split()[1:] if int(t)>0}
G=[]
for g in sorted(OP):
    a=[i for (h,i),v in L.items() if h==g and v in tv][0]; b=[j for (h,j),v in R.items() if h==g and v in tv][0]
    G.append(('AND' if OP[g] in tv else 'OR',a,b))
M=11534680834
def ev(G,n,x):
    w=[i in x for i in range(n)]
    for op,a,b in G: w.append((w[a] and w[b]) if op=='AND' else (w[a] or w[b]))
    return w[-1]
okA=all(ev(G,11,{u,6+v})==bool(M>>(6*u+v)&1) for u in range(6) for v in range(5))
mp=lambda w: w if w<6 else (12 if w==6 else (w if w<=10 else w+2))
H=[('OR',6,11)]+[(op,mp(a),mp(b)) for op,a,b in G]
okO=all(ev(H,12,{u,6+v})==bool(M>>(6*u+v)&1) for u in range(6) for v in range(6))
print('A-prime circuit:',G); print('okA',okA,len(G)); print('lifted:',H); print('okOrig',okO,len(H))

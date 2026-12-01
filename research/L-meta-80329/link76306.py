"""The table of L-meta-76306 (21231567179) is A' transposed plus an empty row (row 2). Map an A' circuit onto it and check all 36 inputs."""
import ast, itertools as it, sys
M=11534680834; A=[[M>>(6*u+v)&1 for v in range(5)] for u in range(6)]
N=21231567179; T=[[N>>(6*u+v)&1 for v in range(6)] for u in range(6)]
rows=[r for r in range(6) if any(T[r])]; assert rows==[0,1,3,4,5] and not any(T[2])
p,q=next((p,q) for p in it.permutations(range(6)) for q in it.permutations(range(5))
         if all(A[p[u]][q[v]]==T[rows[v]][u] for u in range(6) for v in range(5)))
G=ast.literal_eval(open(sys.argv[1]).read())
def mp(w):
    if w<6: return 6+p.index(w)          # A' row wire -> T column wire
    if w<11: return rows[q.index(w-6)]   # A' column wire -> T row wire
    return w+1
H=[(op,mp(a),mp(b)) for op,a,b in G]
def ev(x):
    w=[i in x for i in range(12)]
    for op,a,b in H: w.append((w[a] and w[b]) if op=='AND' else (w[a] or w[b]))
    return w[-1]
print('p',p,'q',q); print(H)
print('ok on 76306 table:',all(ev({r,6+c})==bool(T[r][c]) for r in range(6) for c in range(6)),'gates',len(H))

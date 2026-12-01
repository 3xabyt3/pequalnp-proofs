import sys,pickle
n,L,R,OP,NT=pickle.load(open(sys.argv[1]+'.map','rb')); tv={int(t) for l in open(sys.argv[2]) if l.startswith('v') for t in l.split()[1:] if int(t)>0}
V=[0,1,2,4,5,6,7]; idx={v:i for i,v in enumerate(V)}
E=[(idx[a],idx[b]) for a,b in [(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(4,6),(5,6),(0,7),(2,7),(4,7),(5,7),(6,7)]]
G=[]
for g in range(len(L)):
    a=[w for w,v in enumerate(L[g]) if v in tv][0]; b=[w for w,v in enumerate(R[g]) if v in tv][0]
    if NT[g] and NT[g] in tv: G.append(('NOT',a))
    else: G.append(('AND' if OP[g] in tv else 'OR',a,b))
ok=True
for r in range(128):
    w=[r>>i&1 for i in range(n)]
    for gg in G: w.append(1-w[gg[1]] if gg[0]=='NOT' else (w[gg[1]]&w[gg[2]] if gg[0]=='AND' else w[gg[1]]|w[gg[2]]))
    ok&= w[-1]==int(any(r>>a&1 and r>>b&1 for a,b in E))
print(G); print('ok on 128 rows',ok,'gates',len(G))

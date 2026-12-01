import itertools as it
V=range(6); E=list(it.combinations(V,2)); eid={e:i for i,e in enumerate(E)}
# perfect matchings (synthemes)
PM=[]
def pm(rest,cur):
    if not rest: PM.append(frozenset(cur)); return
    a=rest[0]
    for b in rest[1:]:
        pm([x for x in rest if x not in (a,b)],cur+[eid[(a,b)]])
pm(list(V),[])
assert len(PM)==15
D={(i,j) for i in range(15) for j in range(15) if i<j and not PM[i]&PM[j]}
deg=[sum(1 for p in D if i in p) for i in range(15)]
print('D edges',len(D),'degrees',set(deg))
# totals = 5-cliques of D (1-factorizations)
T=[c for c in it.combinations(range(15),5) if all((a,b) in D for a,b in it.combinations(c,2))]
print('totals',len(T), 'each PM in', set(sum(1 for t in T if i in t) for i in range(15)))
# D edges == pairs in a common total?
inT={(a,b) for t in T for a,b in it.combinations(t,2)}
print('D == union of total cliques:', inT==D, 'each D-edge in exactly one total:', all(sum(1 for t in T if a in t and b in t)==1 for a,b in D))
# check HAM == OR over totals of TH2(PMs in total contained in G)
def ham(mask):
    for p in it.permutations(range(1,6)):
        if p[0]<p[-1]:
            c=(0,)+p
            if all(mask>>eid[tuple(sorted((c[k],c[(k+1)%6])))]&1 for k in range(6)): return True
    return False
ok=True
for mask in range(1<<15):
    have=[all(mask>>e&1 for e in P) for P in PM]
    f2=any(sum(have[i] for i in t)>=2 for t in T)
    if f2!=ham(mask): ok=False;break
print('HAM == OR_T TH2(T):',ok)
# care set for stage 2: distinct PM-subsets that occur
occ={tuple(all(mask>>e&1 for e in P) for P in PM) for mask in range(1<<15)}
print('distinct PM-sets occurring',len(occ),'of',2**15)

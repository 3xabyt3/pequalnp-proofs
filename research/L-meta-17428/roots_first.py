# roots for cnc.py: first gate (wire 15) reads two duads (of the totals-K6) sharing a vertex, or two disjoint duads
# (WLOG by the S6 symmetry on the totals). Op left free. Level 1 => cnc splits gate last-1 next.
import sys, pickle, json, itertools as it
cnf=sys.argv[1]
L,R,OP=pickle.load(open(cnf+'.vars','rb'))
V=range(6); E=list(it.combinations(V,2)); eid={e:i for i,e in enumerate(E)}
PM=[]
def pm(rest,cur):
    if not rest: PM.append(frozenset(cur)); return
    a=rest[0]
    for b in rest[1:]: pm([x for x in rest if x not in (a,b)],cur+[eid[(a,b)]])
pm(list(V),[])
D={(i,j) for i in range(15) for j in range(15) if i!=j and not PM[i]&PM[j]}
T=[set(c) for c in it.combinations(range(15),5) if all((a,b) in D for a,b in it.combinations(c,2))]
duad={i:frozenset(t for t in range(6) if i in T[t]) for i in range(15)}
inv={v:k for k,v in duad.items()}
ch=sorted([inv[frozenset({0,1})],inv[frozenset({0,2})]]); dj=sorted([inv[frozenset({0,1})],inv[frozenset({2,3})]])
print(json.dumps([{"name":"cherry","level":1,"clauses":[[L[15,ch[0]]],[R[15,ch[1]]]]},
                  {"name":"disjoint","level":1,"clauses":[[L[15,dj[0]]],[R[15,dj[1]]]]}]))

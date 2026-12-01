# Fix gen_m selectors to the 75-gate witness's stage 2 (reordered to satisfy the symmetry break) and emit a CNF.
import ast, pickle, itertools as it, sys
code,out=ast.literal_eval(open('w75.txt').read())
V=range(6); E=list(it.combinations(V,2)); eid={e:i for i,e in enumerate(E)}
PM=[]
def pm(rest,cur):
    if not rest: PM.append(frozenset(cur)); return
    a=rest[0]
    for b in rest[1:]: pm([x for x in rest if x not in (a,b)],cur+[eid[(a,b)]])
pm(list(V),[])
# edge-sets of wires
es={i:frozenset([i]) for i in range(15)}
for k,(op,ins) in enumerate(code[:30]): es[15+k]=frozenset().union(*[es[i] for i in ins])
pmof={w:PM.index(es[w]) for w in range(16,45,2)}
st=[(op,ins) for op,ins in code[30:]]  # wires 45.. ; inputs in pmof or >=45
# relabel: stage-2 node ids: matchings 'm<idx>', gates 'g<k>'
nodes=[]
for k,(op,ins) in enumerate(st):
    nodes.append((op,[('m',pmof[i]) if i<45 else ('g',i-45) for i in ins]))
# greedy topological order satisfying r(g)<=r(g+1) when g+1 does not read g: repeatedly pick the ready gate with smallest max-input
pos={}; order=[]
ready=lambda k: all(t=='m' or v in pos for t,v in nodes[k][1])
def wid(t,v): return v if t=='m' else 15+pos[v]
left=set(range(len(nodes)))
while left:
    c=[k for k in left if ready(k)]
    k=min(c,key=lambda k:(max(wid(*x) for x in nodes[k][1]),min(wid(*x) for x in nodes[k][1])))
    pos[k]=len(order); order.append(k); left.remove(k)
s=len(nodes); L,R,OP=pickle.load(open(sys.argv[1]+'.vars','rb'))
units=[]
prevr=None; viol=0
for p,k in enumerate(order):
    g=15+p; op,ins=nodes[k]; a,b=sorted(wid(*x) for x in ins)
    units += [L[g,a], R[g,b], OP[g] if op==0 else -OP[g]]
    if prevr is not None and a!=g-1 and b!=g-1 and b<prevr: viol+=1
    prevr=b
print('gates',s,'symbreak violations',viol, 'last is output', order[-1]==len(nodes)-1)
head,body=open(sys.argv[1]).read().split('\n',1); _,_,nv,nc=head.split()
open('plug.cnf','w').write(f"p cnf {nv} {int(nc)+len(units)}\n"+body+''.join(f"{u} 0\n" for u in units))

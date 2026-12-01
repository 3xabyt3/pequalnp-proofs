# decode a cadical model of gen_m.py into a full 15-edge HAM circuit (30-gate stage 1 + stage 2) and check it
import sys, pickle, itertools as it
sys.path.insert(0, '.')
cnf, model = sys.argv[1], sys.argv[2]
L,R,OP=pickle.load(open(cnf+'.vars','rb'))
tv=set()
for l in open(model):
    if l.startswith('v'): tv |= {int(t) for t in l.split()[1:] if int(t)>0}
gates=sorted(OP)
st2=[]
for g in gates:
    i=[i for (h,i),v in L.items() if h==g and v in tv]; j=[j for (h,j),v in R.items() if h==g and v in tv]
    st2.append((0 if OP[g] in tv else 1, i[0], j[0]))
V=range(6); E=list(it.combinations(V,2)); eid={e:i for i,e in enumerate(E)}
PM=[]
def pm(rest,cur):
    if not rest: PM.append(cur); return
    a=rest[0]
    for b in rest[1:]: pm([x for x in rest if x not in (a,b)],cur+[eid[(a,b)]])
pm(list(V),[])
code=[]; pmw=[]
for p in PM:
    code.append((0,[p[0],p[1]])); code.append((0,[15+len(code)-1,p[2]])); pmw.append(15+len(code)-1)
def wire(w): return pmw[w] if w<15 else 15+30+(w-15)
for op,i,j in st2: code.append((op,[wire(i),wire(j)]))
from verify import check
ok,n=check(code,15+len(code)-1)
print('valid HAM circuit:',ok,'gates',n)
open(cnf+'.circuit','w').write(repr((code,15+len(code)-1)))

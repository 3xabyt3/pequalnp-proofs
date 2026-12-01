# Check a fan-in-2 code list (repo format: (op,[a,b]) op 0=AND 1=OR 2=NOT; wires 0..14 inputs) against HAM_6.
import itertools as it, sys, ast
N=15; FULL=(1<<(1<<N))-1
def var(b):
    t=0
    for k in range(1<<N):
        if k>>b&1: t|=1<<k
    return t
VARS=[var(b) for b in range(N)]
E=list(it.combinations(range(6),2)); eid={e:i for i,e in enumerate(E)}
def hamtab():
    cyc=set()
    for p in it.permutations(range(1,6)):
        if p[0]<p[-1]:
            c=(0,)+p; cyc.add(frozenset(eid[tuple(sorted((c[k],c[(k+1)%6])))] for k in range(6)))
    t=0
    for c in cyc:
        a=FULL
        for e in c: a&=VARS[e]
        t|=a
    return t,cyc
HAM,CYC=hamtab()
def run(code):
    w=list(VARS)
    for op,ins in code:
        assert len(ins)<=2
        if op==0: v=FULL; [v:=v&w[i] for i in ins]
        elif op==1: v=0; [v:=v|w[i] for i in ins]
        else: v=FULL^w[ins[0]]
        w.append(v)
    return w
def check(code,out):
    w=run(code); return w[out]==HAM, len(code)
if __name__=='__main__':
    code,out=ast.literal_eval(open(sys.argv[1]).read())
    print(check(code,out))

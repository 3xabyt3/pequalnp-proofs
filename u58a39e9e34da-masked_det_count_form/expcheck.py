# EXACT closer for candidate mask tuples: does sgn on S_n = sum_u c_u * a_u^(n-k_u) * b_u^k_u, k_u(sigma) = #mask-u cells
# on the graph of sigma (bit row*n+col of mask int), have a solution over the algebraic closure?
# Per term two charts: (a,b)=(1,t) [covers t=0,+-1, constants] or (a,b)=(0,1) [indicator k_u=n, i.e. {0,b} support term].
# Output per tuple: SOLVABLE (Groebner != [1]) or NONE. Usage: expcheck.py n mask1 mask2 ... | expcheck.py n --file F (lines 'LIN x y z ...')
import sys, itertools, sympy as sp
def run(n, masks):
    P=list(itertools.permutations(range(n)))
    sg=[(-1)**sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j]) for p in P]
    ks=[[sum((m>>(p[i]*n+i))&1 for i in range(n)) for p in P] for m in masks]
    r=len(masks); out=[]
    for chart in itertools.product((0,1),repeat=r):
        cs=sp.symbols('c0:%d'%r); ts=sp.symbols('t0:%d'%r)
        gens=list(cs)+[ts[u] for u in range(r) if chart[u]==0]
        eqs=[]
        for s in range(len(P)):
            e=-sg[s]
            for u in range(r):
                k=ks[u][s]
                e+= cs[u]*ts[u]**k if chart[u]==0 else (cs[u] if k==n else 0)
            eqs.append(sp.expand(e))
        G=sp.groebner(eqs,*gens,order='grevlex')
        ok=not (len(G.exprs)==1 and G.exprs[0]==1)
        out.append((chart,ok,None if not ok else G.exprs[:6]))
    return out
if __name__=='__main__':
    n=int(sys.argv[1])
    if sys.argv[2]=='--file':
        for line in open(sys.argv[3]):
            if not line.startswith('LIN'): continue
            ms=list(map(int,line.split()[1:]))
            res=run(n,ms); hit=[c for c,ok,_ in res if ok]
            print('SOLVABLE' if hit else 'NONE', ms, 'charts', hit, flush=True)
    else:
        ms=list(map(int,sys.argv[2:])); res=run(n,ms)
        for c,ok,G in res: print(c, 'SOLVABLE' if ok else 'none', G if ok else '')

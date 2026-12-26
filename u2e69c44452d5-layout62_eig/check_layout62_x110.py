# tool: check_layout62_x110.py (w5 2026-12-26, 2e69c44452d5): exact (Fraction) independent checker of the layout-62 span piece 2e69c44452d5 (x=(1,1,0), y1!=0, A(n)x=0, rays, B row cond, span separation through MAXL with <= 1 blank) on an lr3g PARAMS line; prints OK COUNTEREXAMPLE or the failing hypotheses / colours.
# in: PARAMSFILE MAXL  out: verdict line
# by: w5
# exact independent checker of the 2e69c44452d5 statement on an lr3g PARAMS line (counterexample check): fixed hyps + y1!=0 + x=(1,1,0) + A(n)x=0 + span sep (len<=MAXL, <=1 blank)
import sys, itertools
from fractions import Fraction as Fr
def side(P,o,r,p):
    N=[[P[o+3*i+j] for j in range(3)] for i in range(3)]; u=P[o+9:o+12]; v=P[o+12:o+15]
    M={0:N,1:[[N[i][j]+u[i]*v[j] for j in range(3)] for i in range(3)]}
    for c in range(3):
        b=o+15+14*c; a=[P[b:b+3],P[b+3:b+6]]; bb=[P[b+6:b+9],P[b+9:b+12]]; h=[P[b+12],P[b+13]]
        F=[[N[i][j]+sum(a[k][i]*bb[k][j] for k in range(2) if k<r[c]) for j in range(3)] for i in range(3)]
        L=[u[i]+sum(h[k]*a[k][i] for k in range(2) if p[c]<=k<r[c]) for i in range(3)]
        R=[v[j]+sum(h[k]*bb[k][j] for k in range(2) if k<p[c]) for j in range(3)]
        M[2+2*c]=F; M[3+2*c]=[[F[i][j]+L[i]*R[j] for j in range(3)] for i in range(3)]
    return M
def mv(M,z): return [sum(M[i][j]*z[j] for j in range(3)) for i in range(3)]
def rank(rows):
    rows=[[Fr(t) for t in r] for r in rows]; rk=0
    for c in range(9):
        p=next((i for i in range(rk,len(rows)) if rows[i][c]!=0),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]!=0:
                f=rows[i][c]/rows[rk][c]; rows[i]=[a-f*b for a,b in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def check(P,maxl=3,verbose=True):
    A=side(P,0,[2,1,1],[2,0,0]); B=side(P,57,[0,1,1],[0,0,0]); x=P[114:117]; y=P[117:120]; bad=[]
    if x!=[1,1,0]: bad.append('x')
    if y[1]==0 or any(t not in (0,1) for t in y): bad.append('y')
    if any(mv(A[0],x)): bad.append('A(n)x!=0')
    if mv(A[1],x)==mv(A[0],x): bad.append('At x=An x')
    t=mv(A[2],x)
    if not(t[0]!=0 and t[1]==0 and t[2]==0): bad.append('rayA')
    for i in range(3):
        t=mv(B[2+2*i],y)
        if not all((t[j]!=0)==(j==i) for j in range(3)): bad.append(f'rayB{i}')
        for d in range(2):
            for j in range(1,3):
                if j!=i and B[2+2*i+d][j]!=B[d][j]: bad.append(f'row{i}{d}{j}')
    W=[w for L in range(maxl+1) for w in itertools.product(range(8),repeat=L) if sum(e<2 for e in w)<=1]
    T={}
    for w in W:
        a=x
        for e in w: a=mv(A[e],a)
        b=y
        for e in reversed(w): b=mv(B[e],b)
        T[w]=[a[i]*b[j] for i in range(3) for j in range(3)]
    for c in range(3):
        cl=lambda w: all(e%2==1 or e==2+2*c for e in w)
        D=[T[w] for w in W if not cl(w)]; rb=rank(D)
        ins=[w for w in W if cl(w) and rank(D+[T[w]])==rb]
        if ins: bad.append(f'sep c{c}: {len(ins)} clean in span (rank {rb}) e.g. {ins[:3]}')
    if verbose: print('OK COUNTEREXAMPLE' if not bad else 'FAIL '+'; '.join(bad))
    return bad
if __name__=='__main__':
    maxl=int(sys.argv[2]) if len(sys.argv)>2 else 3
    for line in open(sys.argv[1]):
        if line.startswith('PARAMS'): check([int(t) for t in line.split()[1:121]],maxl)

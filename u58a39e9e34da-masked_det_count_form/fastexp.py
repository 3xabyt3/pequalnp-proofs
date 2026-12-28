# FAST EXACT screen for labeled 3-term S_4 candidates (consult, 8a9d09c8fddd). For each LIN partition triple and each k-labeling:
# exact additive solution h = h0 + gauge; if the kernel is only the constants (dim 2), every chart (c t^k, t in C incl. 0, or
# indicator [k=4]) satisfies Q_i(g) = v_{i+1}^(d+e) - v_i^e v_{i+2}^d = 0 on consecutive level triples, v = h0_u + g_u.
# Gamma_u = roots of gcd_i Q_i (exact, sympy); need g1 in G1, g2 in G2, -g1-g2 in G3 (resultant test).
# Survivors (or larger kernels) go to expcheck.run (Groebner, exact). Args: lin_file start end
import sys, itertools, numpy as np, time
from fractions import Fraction as Fr
import sympy as sp
sys.path.insert(0,'.'); import expcheck
n=4; P=list(itertools.permutations(range(n)))
SG=[(-1)**sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j]) for p in P]
bits=np.array([[ (p[i]*4+i) for i in range(n)] for p in P]); allm=np.arange(65536)
K=np.zeros((65536,24),dtype=np.int64)
for i in range(n): K+= (allm[:,None]>>bits[None,:,i])&1
def canon(k):
    lab={}; return tuple(lab.setdefault(x,len(lab)) for x in k)
PL={}
for m in range(65536):
    kt=tuple(int(x) for x in K[m]); d=PL.setdefault(canon(kt),{})
    if tuple(4-x for x in kt) in d: continue
    d.setdefault(kt,m)
def solve(ks):
    levs=[sorted(set(k)) for k in ks]; cols=[(u,l) for u in range(3) for l in levs[u]]
    M=[[Fr(1 if ks[u][s]==l else 0) for (u,l) in cols]+[Fr(SG[s])] for s in range(24)]
    nc=len(cols); r=0; piv=[]
    for c in range(nc):
        p=next((i for i in range(r,24) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=1/M[r][c]; M[r]=[x*inv for x in M[r]]
        for i in range(24):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    if any(M[i][nc]!=0 for i in range(r,24)): return None
    h0=[Fr(0)]*nc
    for i,c in enumerate(piv): h0[c]=M[i][nc]
    return levs,cols,h0,nc-r
g=sp.Symbol('g'); a_=sp.Symbol('a'); b_=sp.Symbol('b')
def gamma_poly(levs,vals):
    # returns sympy poly gcd in g (None = all g allowed)
    G=None
    for i in range(len(levs)-2):
        d=levs[i+1]-levs[i]; e=levs[i+2]-levs[i+1]
        Q=sp.expand((vals[i+1]+g)**(d+e)-(vals[i]+g)**e*(vals[i+2]+g)**d)
        if Q==0: continue
        G=sp.Poly(Q,g) if G is None else sp.gcd(G,sp.Poly(Q,g))
        if G.degree()==0: return 'EMPTY'
    return G
def screen(ks):
    s=solve(ks)
    if s is None: return 'NOLIN'
    levs,cols,h0,kdim=s
    if kdim!=2: return 'GROEBNER'
    Gs=[]
    for u in range(3):
        vals=[sp.Rational(h0[cols.index((u,l))].numerator,h0[cols.index((u,l))].denominator) for l in levs[u]]
        Gs.append(gamma_poly(levs[u],vals))
    if 'EMPTY' in Gs: return 'DEAD'
    fin=[G for G in Gs if G is not None]
    if len(fin)<=1: return 'GROEBNER'
    # gauge: g1=a, g2=b, g3=-a-b
    e1=Gs[0].as_expr().subs(g,a_) if Gs[0] is not None else None
    e2=Gs[1].as_expr().subs(g,b_) if Gs[1] is not None else None
    e3=Gs[2].as_expr().subs(g,-a_-b_) if Gs[2] is not None else None
    ex=[x for x in (e1,e2,e3) if x is not None]
    if len(ex)==2:
        # two finite sets, one free gauge -> always consistent unless the two constraints involve the same single variable
        if e3 is None or True:
            pass
        return 'GROEBNER'
    R=sp.resultant(e2,e3,b_)
    G1=sp.gcd(sp.Poly(R,a_),sp.Poly(e1,a_))
    return 'DEAD' if G1.degree()==0 else 'GROEBNER'
if __name__=='__main__':
    lines=[l for l in open(sys.argv[1]) if l.startswith('LIN') and len(l.split())==8]
    st,en=int(sys.argv[2]),int(sys.argv[3]); t0=time.time(); cnt={}; sol=0
    for l in lines[st:en]:
        ms=list(map(int,l.split()[1:4]))
        labs=[list(PL[canon(tuple(int(x) for x in K[m]))].items()) for m in ms]
        for combo in itertools.product(*labs):
            ks=[kv for kv,_ in combo]; res=screen(ks); cnt[res]=cnt.get(res,0)+1
            if res=='GROEBNER':
                out=expcheck.run(4,[m for _,m in combo]); hit=[c for c,ok,_ in out if ok]
                if hit: sol+=1; print('SOLVABLE masks',[m for _,m in combo],'charts',hit,[G for c,ok,G in out if ok][:1],flush=True)
    print('lines',st,min(en,len(lines)),'of',len(lines),'screen',cnt,'groebner-solvable',sol,'time %.1f'%(time.time()-t0),flush=True)

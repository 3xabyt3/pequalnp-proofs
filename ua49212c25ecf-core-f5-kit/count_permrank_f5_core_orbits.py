#!/usr/bin/env python3
# tool: R_F5(perm_5) Z3/CORE classes: orbits of the C01 classes (B2 B3 3x3 block codes, torus-canonical, u2199 c01.txt format; B2(0,0)=0 local,
#       B3 gauge diag 1, (1,2)=1) under the stabiliser of block cell (2,2): rows (3 4), cols (3 4), transpose (order 8; odd swaps carry the
#       row-0 sign = -1 on block row 0 of B2; B3 renormalised). Checks every image is in the list; with S1 counts, checks they are orbit-constant
#       and reports ordered pairs (sum S1^2) and unordered pairs per orbit rep (0<->1 symmetry maps pair (i,j) to (j,i)).
# in: count_permrank_f5_core_orbits.py <c01 class file> [<s1 file: 'cls ...' lines, cls = index into the class file>]...
#     (several (class file, s1 file) pairs may be given as CLS:S1 arguments)   out: orbit counts + pairs; orbits.txt (class:B3:S1 per orbit)
# by: w5 2026-12-29 (a49212c25ecf): CORE 220 classes -> 36 orbits (21x8, 11x4, 4x2); pairs 1,270,656 -> 205,217 ordered / 103,747 unordered.
import sys, itertools
from collections import Counter
P=5; inv=[0,1,3,2,4]; units=[1,2,3,4]
def m(s): return [[int(s[3*r+c]) for c in range(3)] for r in range(3)]
G=[([x0,x1,x2],[y0,y1,inv[x0*x1*x2*y0*y1%P]]) for x0,x1,x2,y0,y1 in itertools.product(units,repeat=5)]
def canB2(B): return min(''.join(str(B[r][c]*xs[r]*ys[c]%P) for r in range(3) for c in range(3)) for xs,ys in G)
def normB3(B):
    best=None
    for x in itertools.product(units,repeat=3):
        y=[inv[x[r]*B[r][r]%P] for r in range(3)]
        T=[[B[r][c]*x[r]*y[c]%P for c in range(3)] for r in range(3)]
        if T[1][2]!=1: continue
        code=(T[0][1],T[0][2],T[1][0],T[2][0])
        if best is None or code<best[0]: best=(code,T)
    return ''.join(str(v) for row in best[1] for v in row)
sw=[0,2,1]
neg=lambda B:[[(-B[0][c])%P for c in range(3)]]+[B[1],B[2]]
GENS=[lambda B:neg([[B[sw[r]][c] for c in range(3)] for r in range(3)]),
      lambda B:neg([[B[r][sw[c]] for c in range(3)] for r in range(3)]),
      lambda B:[[B[c][r] for c in range(3)] for r in range(3)]]
def main():
    cls=[]; S={}
    for arg in sys.argv[1:]:
        cf,_,sf=arg.partition(':')
        C=[tuple(l.split()[:2]) for l in open(cf) if l.strip()]
        cls+=C
        if sf:
            cnt=Counter(int(l.split()[0]) for l in open(sf) if l.strip())
            for i,c in enumerate(C): S[c]=cnt.get(i,0)
    cset=set(cls); seen=set(); orbs=[]
    for x in cls:
        if x in seen: continue
        orb={x}; fr=[x]
        while fr:
            y=fr.pop()
            for g in GENS:
                z=(canB2(g(m(y[0]))), normB3(g(m(y[1]))))
                if z not in cset: print('MISS', y, '->', z); continue
                if z not in orb: orb.add(z); fr.append(z)
        seen|=orb; orbs.append(sorted(orb))
    print('classes',len(cls),'orbits',len(orbs),'sizes',dict(Counter(len(o) for o in orbs)))
    if S:
        print('orbits with unequal S1',sum(1 for o in orbs if len({S.get(x) for x in o})>1))
        print('ordered pairs all',sum(S[x]**2 for x in cls),'per orbit rep',sum(S[o[0]]**2 for o in orbs),
              'unordered per rep',sum(S[o[0]]*(S[o[0]]+1)//2 for o in orbs))
    open('orbits.txt','w').write(''.join(' '.join(f'{a}:{b}:{S.get((a,b),"")}' for a,b in o)+'\n' for o in orbs))
if __name__=='__main__': main()

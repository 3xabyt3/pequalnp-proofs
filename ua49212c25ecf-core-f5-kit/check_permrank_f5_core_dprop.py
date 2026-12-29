#!/usr/bin/env python3
# tool: R_F5(perm_5) CORE D layer WITHOUT certificates: for every (S1, S2) pair of each class, propagate through the 36 D-perm equations
#       c0 Pi0[u] + c1 Pi1[v] = h of comb.c (one live unknown -> fix it, none -> residual must be 0; repeat to fixpoint); dead = pair killed.
# in: run in a dir holding c01.txt (u2199 class list), s1all.txt (u2199 S1 records) and ../core_orbits.txt (orbit list; first class per line = rep)
# out: 'rep pairs N killed by propagation K left L by round [...]'
# by: Opus consult for w5 2026-12-29 (a49212c25ecf), rerun by w5: 205,217 rep pairs -> 885 left (204,276 / 44 / 12 by round).
# Rep pairs (36 orbit reps): which die by PROPAGATION only (no Gaussian elimination): substitute known unknowns, an equation with 0 live
# unknowns must have residual 0, one with 1 live unknown fixes it (conflict = kill). Same data/conventions as comb.c / onekill.py.
P=5; inv=[0,1,3,2,4]
cls=[l.split() for l in open('c01.txt')]
reps=set(tuple(line.split()[0].split(':')[:2]) for line in open('core_orbits.txt') if line.split())
S={}
for l in open('s1all.txt'):
    c,a1,a2,a3,a4=l.split(); S.setdefault(int(c),[]).append(tuple([int(x) for x in s] for s in (a1,a2,a3,a4)))
def sgn(q):
    s=1
    for i in range(5):
        for j in range(i+1,5):
            if q[i]>q[j]: s=-s
    return s
D=[]
for a in range(3):
  for b in range(3):
    if a==b: continue
    for r0 in range(3):
      for r1 in range(3):
        if r0==r1: continue
        rc=3-r0-r1; cc=3-a-b; q=[0]*5; q[0]=a+2;q[1]=b+2;q[r0+2]=0;q[r1+2]=1;q[rc+2]=cc+2
        D.append((a,b,r0,r1,rc,cc,sgn(q)%P))
tot=0; k1=0; kp=0; rounds={}
for k,(b2,b3) in enumerate(cls):
    if (b2,b3) not in reps or k not in S: continue
    B2=[int(x) for x in b2]; B3=[int(x) for x in b3]; L=S[k]
    for s1 in L:
      for s2 in L:
        tot+=1; E=[]
        for (a,b,r0,r1,rc,cc,sg) in D:
            c0=s2[1][r0*3+a]*s2[0][rc*3+cc]%P; c1=s1[1][r1*3+b]*s1[0][rc*3+cc]%P
            h=(sg-s2[2][r0*3+a]*s1[2][r1*3+b]*B2[rc*3+cc]-s2[3][r0*3+a]*s1[3][r1*3+b]*B3[rc*3+cc])%P
            E.append((r1*3+b,c0,9+r0*3+a,c1,h))
        val=[None]*18; dead=False; rnd=0; changed=True
        while changed and not dead:
            changed=False; rnd+=1
            for (u,c0,v,c1,h) in E:
                lu = c0 and val[u] is None; lv = c1 and val[v] is None
                res=h
                if c0 and val[u] is not None: res=(res-c0*val[u])%P
                if c1 and val[v] is not None: res=(res-c1*val[v])%P
                if not lu and not lv:
                    if res: dead=True; break
                elif lu and not lv: val[u]=res*inv[c0]%P; changed=True
                elif lv and not lu: val[v]=res*inv[c1]%P; changed=True
        if dead:
            kp+=1; rounds[rnd]=rounds.get(rnd,0)+1
print("rep pairs",tot,"killed by propagation",kp,"left",tot-kp,"by round",sorted(rounds.items()))

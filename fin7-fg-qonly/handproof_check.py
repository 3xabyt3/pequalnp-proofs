# Exact check of the hand proof for fb9440044b15, branch F({0}^c)=F({1}^c)=-32 (all four F{2} options),
# using ONLY Q = F + F o compl facts: pair option sets (value ranges + pair mod 9), triple ranges,
# triple formula (deg Q <= 2) and row sums of rows 0 and 1.
# Usage: python3 -I handproof_check.py
import itertools, random
P2=[e*2**a for e in (1,-1) for a in range(3)]          # F(pair)  in +-{1,2,4}
C5=[e*2**a for e in (1,-1) for a in range(6)]          # F(pair^c) in +-2^[0,5]
T3=[e*2**a for e in (1,-1) for a in range(4)]          # F(triple) in +-2^[0,3]
C4=[e*2**a for e in (1,-1) for a in range(5)]          # F(triple^c) in +-2^[0,4]
def pairopts(Fi,Fj):
    return sorted(set(P+c for P in P2 for c in C5 if (P+c-3*(Fi+Fj+P))%9==0))
TRI=sorted(set(t+c for t in T3 for c in C4))           # all possible Q(triple)
TRI3=[x for x in TRI if x%3==0]
print('Q(triple) multiples of 3:',TRI3)
assert min(TRI)==-24 and max(TRI)==24 and 21 not in TRI and -21 not in TRI
ok3=set(TRI3)
O01=pairopts(2,2); O02m=pairopts(2,-1); O02p=pairopts(2,2); O0i=pairopts(2,1); Oij=pairopts(1,1)
print('Q{0,1} options',O01); print('Q{0,2} options F{2}=-1:',O02m,' F{2}=2:',O02p)
print('Q{0,i} options (i light)',O0i); print('Q{i,j} options (i,j light)',Oij)
assert O02m==O01==O02p
assert all(x>=-36 for x in O01) and sorted(O01)[:2]==[-36,-12]
assert min(O0i)==-30 and sorted(O0i)[:2]==[-30,-15]
# --- Lemma L1: Q{0i}=Q{0j}=Q{0k}=-30 for three light i,j,k is impossible.
# Q{0ij} = Q{ij} - 30 (Q{0}=-30, Q{i}=Q{j}=0, Q(empty)=0); Q{ijk} = Q{ij}+Q{ik}+Q{jk}.
good=[x for x in Oij if (x-30) in ok3]
print('L1: Q{i,j} allowed when Q{0i}=Q{0j}=-30:',good)
bad=[c for c in itertools.product(Oij,repeat=3) if all((x-30) in ok3 for x in c) and sum(c) in ok3]
print('L1 survivors (should be []):',bad); assert not bad
# --- Main enumeration with u_i=Q{0i}+30, u'_i=Q{1i}+30, v=Q{01}+36, w0=Q{02}+36, w1=Q{12}+36
U=[x+30 for x in O0i]; V=[x+36 for x in O01]
vecs={}
for u in itertools.product(U,repeat=4):
    if sum(1 for x in u if x==0)<=2: vecs.setdefault(sum(u),[]).append(u)   # L1
F2={(-1,-2):-3,(-1,16):15,(2,4):6,(2,-32):-30}
total=0
for f2,q in F2.items():
    assert q==f2[0]+f2[1]
    sols=0; rows01=0
    for v in V:
      for w0 in V:
        for u in vecs.get(q+42-v-w0,[]):           # row 0: v+w0+sum u = q+42
          for w1 in V:
            Q012=v+w0+w1-48-q                     # triple {0,1,2}
            for up in vecs.get(q+42-v-w1,[]):     # row 1
              rows01+=1
              if Q012 not in ok3: continue
              if all((v+u[i]+up[i]-36) in ok3 for i in range(4)):   # triples {0,1,i}
                  sols+=1
    print('F{2}=%s Q{2}=%d: row0/row1/L1 combos %d, surviving triple {0,1,2} and {0,1,i}: %d'%(f2,q,rows01,sols))
    total+=sols
print('TOTAL survivors (should be 0):',total)
# --- cross-check: full DFS on the proof's fact set WITHOUT the L1 shortcut (light pairs as variables):
# vars Q01,Q02,Q12,Q0i,Q1i,Qij ; facts rows 0,1 ; triples {0,1,2},{0,1,i},{0,i,j},{1,i,j},{i,j,k}
def fullcheck(q,Q1sing=-30):
    L=[3,4,5,6]; Qs={0:-30,1:Q1sing,2:q,3:0,4:0,5:0,6:0}
    A=sum(Qs.values()); cnt=[0]
    def T(Q,x,y,z): return Q[(x,y)]+Q[(x,z)]+Q[(y,z)]-Qs[x]-Qs[y]-Qs[z]
    lp=[(i,j) for i,j in itertools.combinations(L,2)]
    for q01 in O01:
     for q02 in O01:
      for q12 in O01:
        if (q01+q02+q12-Qs[0]-Qs[1]-Qs[2]) not in ok3: continue
        for r0 in itertools.product(O0i,repeat=4):
          if q01+q02+sum(r0)!=3*Qs[0]+A: continue
          for r1 in itertools.product(O0i,repeat=4):
            if q01+q12+sum(r1)!=3*Qs[1]+A: continue
            Q={(0,1):q01,(0,2):q02,(1,2):q12}
            for k,i in enumerate(L): Q[(0,i)]=r0[k]; Q[(1,i)]=r1[k]
            if any(T(Q,0,1,i) not in ok3 for i in L): continue
            def dfs(k):
                if k==len(lp): cnt[0]+=1; return
                i,j=lp[k]
                for x in Oij:
                    Q[(i,j)]=x
                    if T(Q,0,i,j) in ok3 and T(Q,1,i,j) in ok3 and all(T(Q,a,b,c) in ok3 for a,b,c in itertools.combinations(L,3) if (a,b) in Q and (a,c) in Q and (b,c) in Q):
                        dfs(k+1)
                    del Q[(i,j)]
            dfs(0)
    return cnt[0]
for f2,q in F2.items():
    print('cross-check fact-set DFS F{2}=%s: solutions'%(f2,),fullcheck(q))
# --- identities used: random F of degree <= 3 on 7 bits, Q = F + F o compl
pc=lambda s: bin(s).count('1')
for trial in range(20):
    c={t:random.randint(-9,9) for t in range(128) if pc(t)<=3}
    F=[sum(c[t] for t in c if t&s==t) for s in range(128)]
    Q=[F[s]+F[127^s] for s in range(128)]
    for i in range(7):
        assert sum(Q[(1<<i)|(1<<j)] for j in range(7) if j!=i)==3*Q[1<<i]+sum(Q[1<<j] for j in range(7))-4*Q[0]
    for x,y,z in itertools.combinations(range(7),3):
        b=lambda *e: sum(1<<k for k in e)
        assert Q[b(x,y,z)]==Q[b(x,y)]+Q[b(x,z)]+Q[b(y,z)]-Q[b(x)]-Q[b(y)]-Q[b(z)]+Q[0]
print('row-sum identity and triple formula: OK on 20 random degree-3 F')

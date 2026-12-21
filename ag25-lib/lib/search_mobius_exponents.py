#!/usr/bin/env python3
# tool: exhaustive search over exponent assignments e: subsets of [n] -> N with f(S)=2^e(S) whose Moebius transform vanishes above size a (degree <= a), through staged filters (power of 2 above degree, odd c f(A), odd c g(U-A), g degree, covering), n and a given
# in: N A   (n = ground size, a = degree bound)   out: 'survivor e by set: {...}' per stage-3 survivor, 'FOUND e=[...]' on success, final 'tried T found F stages: [...]'
# by: linux-harvest-B 2026-12-20 (from w5/sw/sw3.py; sw.py sw2.py are earlier copies)
# usage: python3 -I search_mobius_exponents.py 4 2   (4 2: 11664 assignments, 0.7 s; 5 2 takes > 1 min)
import itertools as it, sys
n=int(sys.argv[1]); a=int(sys.argv[2])
N=1<<n
pc=[bin(m).count('1') for m in range(N)]
subs=[[t for t in range(N) if t&m==t] for m in range(N)]
def mob(h,S): return sum((-1)**pc[T]*h[T] for T in subs[S])
A=(1<<a)-1; U=N-1; UA=U^A
small=[m for m in range(N) if pc[m]<=a]
big=[m for m in range(N) if pc[m]>a]
found=0; tried=0
ST=[0]*7
for vals in it.product(*[range(pc[m]+1) for m in small]):
    tried+=1
    e=[None]*N
    for m,v in zip(small,vals): e[m]=v
    f=[0]*N
    for m in small: f[m]=2**e[m]
    # Möbius coefficients of f vanish above size a  =>  f(S) = sum over T<=S, |T|<=a of mu(T), mu(T)=sum_{U<=T}(-1)^{|T|-|U|} f(U)
    mu={m:sum((-1)**(pc[m]-pc[t])*f[t] for t in subs[m]) for m in small}
    ok=True
    for m in sorted(big,key=lambda x:pc[x]):
        v=sum(mu[t] for t in subs[m] if pc[t]<=a)
        if v<=0 or v&(v-1): ok=False;break
        k=v.bit_length()-1
        if k>pc[m]: ok=False;break
        e[m]=k; f[m]=v
    if not ok: continue
    ST[0]+=1
    # c f S = (-1)^|S| mu(S) convention: c f S = sum (-1)^|T| f T
    if mob(f,A)%2==0: continue
    ST[1]+=1
    g=[2**(pc[m]-e[m]) for m in range(N)]
    if mob(g,UA)%2==0: continue
    ST[2]+=1
    if any(mob(g,S)!=0 for S in range(N) if pc[S]>n-a): continue
    ST[3]+=1
    print('survivor e by set:',{format(m,'0%db'%n)[::-1]:e[m] for m in range(N)})
    cf=[mob(f,S) for S in range(N)]
    good=True
    for i in range(n):
        if not any(pc[S]==a and cf[S]!=0 and (((S>>i)&1)==1)==(a<=i) for S in range(N)): good=False;break
    if not good: continue
    ST[4]+=1
    D=[T for T in range(N) if sum((-1)**pc[S&T]*f[S] for S in range(N))%3!=0]
    if len(D)>=4 and len(D)%3==1 and all(pc[t]==a and cf[t]%3!=0 and mob(g,U^t)%3!=0 for t in D):
        found+=1; print('FOUND e=',e); break
print('tried',tried,'found',found,'stages: degree/power2, odd cf(A), odd cg(U-A), g degree, covering:',ST[:5])

# tool: list_kill_failures.py (layout 101 SIS/SIS screen piece hypothesis checker, 00d979e653d3)
# in: lr3g/lr3x PARAMS file(s)  out: per-hypothesis report lines
# by: w5 2026-12-25
import re,sys,itertools,sympy as sp
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'check_xstab_hyps.py')).read().split('def check')[0])
LN={('N',0):'_-',('N',1):'_+',(0,0):'R-',(0,1):'R+',(1,0):'B-',(1,1):'B+',(2,0):'G-',(2,1):'G+'}
t=open(sys.argv[1]).read(); P=list(map(int,re.findall(r'^PARAMS (.*)$',t,re.M)[-1].split()))
A,u,v=side(pA,P[0:57]); B,u2,v2=side(pB,P[57:114]); x=sp.Matrix(P[114:117]); y=sp.Matrix(P[117:120])
def runA(w):
    z=x
    for e in w: z=A[e]*z
    return z
def runB(w):
    z=y
    for e in reversed(w): z=B[e]*z
    return z
letters=[('N',0),('N',1)]+[(c,b) for c in range(3) for b in (0,1)]
from collections import Counter
cnt=Counter(); ex={}
for c in range(3):
  print('c',c,'rank K_A',A[(c,0)].rank(),'rank K_A^3',(A[(c,0)]**3).rank(),'rank K_B',B[(c,0)].rank(),'rank K_B^3',(B[(c,0)]**3).rank(),'x stab',stable(A[(c,0)],x),'y stab',stable(B[(c,0)],y))
  for d in range(3):
    if c==d: continue
    cl=[e for e in letters if e[1]==1 or e[0]==d]
    for n in range(4):
      for w in itertools.product(cl,repeat=n):
        if sum(1 for e in w if e[0]=='N')>1: continue
        for k in range(n+1):
          uu=w[:k]; vv=w[k:]
          if stable(A[(c,0)],runA(uu)) and stable(B[(c,0)],runB(vv)):
            cnt[(c,d)]+=1; ex.setdefault((c,d),[]).append('u=['+','.join(LN[e] for e in uu)+'] v=['+','.join(LN[e] for e in vv)+']')
for k in sorted(cnt): print(k,cnt[k],ex[k][:4])

# tool: check_third_k.py (layout 101 SIS/SIS screen piece hypothesis checker, 00d979e653d3)
# in: lr3g/lr3x PARAMS file(s)  out: per-hypothesis report lines
# by: w5 2026-12-25
# pair-fit KILL-THIRD test: for fitted colours {c1,c2} and third d, report the length-1 kill tests with the K_d letter
import re,sys,sympy as sp
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'check_xstab_hyps.py')).read().split('def check')[0])
for fn in sys.argv[1:]:
    t=open(fn).read()
    if not re.search(r'^FOUND',t,re.M): print(fn,'no fit'); continue
    oc=int(re.search(r'ONLYC=(\d)',fn) .group(1)) if 'ONLYC=' in fn else None
    P=list(map(int,re.findall(r'^PARAMS (.*)$',t,re.M)[-1].split()))
    A,u,v=side(pA,P[0:57]); B,u2,v2=side(pB,P[57:114]); x=sp.Matrix(P[114:117]); y=sp.Matrix(P[117:120])
    m=re.search(r'pc(\d)_',fn) or re.search(r'/c(\d)_',fn) or re.search(r'p01',fn)
    fit={'3':(0,1),'5':(0,2),'6':(1,2)}[m.group(1)] if m and m.groups() else (0,1)
    d=3-sum(fit)
    out=[]
    for c in fit:
        Kc,Kc2=A[(c,0)],B[(c,0)]
        out.append('c%d: x-stab %s Kd.x-stab %s | y-stab %s Kd.y-stab %s'%(c,stable(Kc,x),stable(Kc,A[(d,0)]*x),stable(Kc2,y),stable(Kc2,B[(d,0)]*y)))
    print(fn.split('/')[-1],'fit',fit,'third',d,' ; '.join(out))

# ROW inequality (tools/lib/lean/rowproj_ag25 rowK1): for any family of zero boxes covering all rows,
#   sum_i f(W_i,Q_i) <= #boxes,  f = 196(24+W)^2/(115800+9650W+25W^2+16900Q), W_i = sum_k (m-1), Q_i = sum_k (m-1)^2 over the 24 zeros of row i
from fractions import Fraction as Fr
def f(W,Q): return Fr(196*(24+W)**2, 115800+9650*W+25*W*W+16900*Q)
def F(W):   # multiplicity <= 3: Q = W + 2t, t <= W//2, d2 + t <= 24
    best=None
    for t in range(0,W//2+1):
        if (W-2*t)+t<=24:
            v=f(W,W+2*t)
            if best is None or v<best: best=v
    return best
def hull(maxW=48):
    pts=[(W,F(W)) for W in range(maxW+1)]
    h=[]
    for p in pts:
        while len(h)>=2 and (h[-1][1]-h[-2][1])*(p[0]-h[-2][0]) >= (p[1]-h[-2][1])*(h[-1][0]-h[-2][0]): h.pop()
        h.append(p)
    lines=[]  # F^(W) >= a - s W
    for (w0,v0),(w1,v1) in zip(h,h[1:]):
        s=-(v1-v0)/(w1-w0); a=v0+s*w0
        lines.append((a,s,w0,w1))
    return h,lines
if __name__=='__main__':
    print('F(W) all-triple, W=0..24:',[round(float(F(W)),4) for W in range(25)])
    print('f(W,W) no-triple, W=0..24:',[round(float(f(W,W)),4) for W in range(25)])
    print('min no-triple',min((float(f(W,W)),W) for W in range(49)),' 14/25 =',14/25)
    h,lines=hull(); print('hull pts',[(w,round(float(v),4)) for w,v in h])
    # pair-independent: min sum_i f(W_i, W_i+2 t_i) given total excess E and total triple cells T (25 rows)
    import math
    def dp(E,rows=25):
        # best[e][t] = min sum over rows processed
        INF=float('inf')
        opts=[(W,t,float(f(W,W+2*t))) for W in range(0,41) for t in range(0,W//2+1)]
        Tm=E//2
        best=[[INF]*(Tm+1) for _ in range(E+1)]; best[0][0]=0.0
        for r in range(rows):
            nb=[[INF]*(Tm+1) for _ in range(E+1)]
            for e in range(E+1):
                be=best[e]
                for t in range(Tm+1):
                    v=be[t]
                    if v==INF: continue
                    for W,tt,c in opts:
                        if e+W<=E and t+tt<=Tm:
                            if v+c<nb[e+W][t+tt]: nb[e+W][t+tt]=v+c
            best=nb
        # min over e<=E for each T
        res=[min(best[e][t] for e in range(E+1)) for t in range(Tm+1)]
        return res
    for E in (148,136,121,98):
        res=dp(E)
        # prefix-min over T' <= T
        pm=[]; m=float('inf')
        for v in res: m=min(m,v); pm.append(m)
        Tmin=next((t for t,v in enumerate(pm) if v<=14),None)
        print('E<=%d: min row-sum with T=0: %.4f ; smallest T with sum<=14: %s ; all-triple min %.4f'%(E,pm[0],Tmin,pm[-1]))

"""Instance data for the fee>=1568 line (shared by sim.py and gen.py)."""
OPT=[1164,1304,1416,1808,3084,3336,4364,5648,6156,6408,6528,16784,17160,17680,18696,18704,19200,20500,20996,21248,34056,82184,82688,98568,99584,132232,133132,133380,137472,164872,164992,165892,166144,169984,197760,278800,295944,297216,297984,328208,332800,394248,397568,525448,540936,544772,557320,557328,558088,590088,606216,606464,656392,656400,656512,656896,659968,672000,787464,787968,1050888,1051904,1067024,1083648,1148928,1181952,1184768,1246208,1442816,1445888,1573904,1708032,2099464,2099472,2113560,2361352,2492416,2753536,4210952,6292736,16793864,16795904,17302536,17334528,18876672,19398912,20971784]
INITIAL=[0,1,5,6,13,23]
PINS=[(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)]
F30=(1<<30)-1
def zero(i,j):
    if j<25: return (i%5)!=((j//5)*(i//5)+j%5)%5
    return (i//5)!=(j-25)
ZR=[sum(1<<j for j in range(30) if zero(i,j)) for i in range(25)]
def cols(T):
    c=F30
    for i in T: c&=ZR[i]
    return c
def setup(n):
    h=n if n<398 else n+1
    code=OPT[h//10]
    B=[i for i in range(25) if code>>i&1]
    IB=sorted(set(INITIAL)|set(B))
    u=IB[h%10] if h%10<len(IB) else 0
    S=[i for i in IB if i!=u]
    cI=cols(INITIAL); cB=cols(B)
    pin={i:j for i,j in PINS}
    rows=[]  # per S row: field (30 bits) of initial uncovered cells incl pin bit
    for i in S:
        e=ZR[i]
        if i in INITIAL: e&=~cI
        if i in B: e&=~cB
        if i in pin: e&=~(1<<pin[i]); e|=1<<pin[i]
        rows.append(e)
    return dict(n=n,h=h,B=B,u=u,S=S,rows=rows,pin=pin)
def U0(inst):
    return sum(f<<(30*r) for r,f in enumerate(inst['rows']))
def covT(inst,t):
    """coverage mask (270 bits) of subset t (bitmask over S indices), pins excluded"""
    S=inst['S']; T=[S[r] for r in range(len(S)) if t>>r&1]
    c=cols(T); m=0
    for r in range(len(S)):
        if t>>r&1:
            f=c
            if S[r] in inst['pin']: f&=~(1<<inst['pin'][S[r]])
            m|=f<<(30*r)
    return m

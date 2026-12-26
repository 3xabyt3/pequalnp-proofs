# local search (best-response swaps) for max D-cover by KV closed row-0-free boxes
import sys, struct, numpy as np, random, time
B=[int(x) for x in sys.argv[1].split(',')]; C=[int(x) for x in sys.argv[2].split(',')]; T=float(sys.argv[3]) if len(sys.argv)>3 else 200
KV=8
mask=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
Z=np.array([[0 if (mask[i]>>j)&1 else 1 for j in range(30)] for i in range(25)],dtype=bool)
raw=open('blocks.bin','rb').read()
n=struct.unpack_from('<I',raw)[0]; v=np.frombuffer(raw,dtype='<u4',count=2*n,offset=4).astype(np.int64)
U=v[0::2]; Lc=v[1::2]
Rb=((U[:,None]>>np.arange(25))&1).astype(bool); Cb=((Lc[:,None]>>np.arange(30))&1).astype(bool)
def cols(rs):
    c=np.ones(30,bool)
    for i in rs: c&=Z[i]
    return c
a=np.zeros((25,30),bool)
for S in ([0,1,5,6,13,23],B,C):
    c=cols(S); a[np.ix_(S,np.where(c)[0])]=True
D=Z&~a; nD=int(D.sum()); need=nD-(3*nD)//11
el=np.where((Rb.sum(1)>=2)&~Rb[:,0])[0]
R=Rb[el].astype(np.float32); Cc=Cb[el].astype(np.float32)
g0=((R @ D.astype(np.float32))*Cc).sum(1)
keep=np.where(g0>=20)[0]; R=R[keep]; Cc=Cc[keep]; el=el[keep]
print('pool',len(el),flush=True)
def cover(sel):
    m=np.zeros((25,30),np.int32)
    for p in sel: m[np.ix_(Rb[el[p]],Cb[el[p]])]+=1
    return m
rng=random.Random(int(sys.argv[4]) if len(sys.argv)>4 else 1); best=0; t0=time.time(); bestsel=None
while time.time()-t0<T:
    sel=list(rng.sample(range(len(el)),KV))
    improved=True
    while improved:
        improved=False
        for k in range(KV):
            m=cover(sel[:k]+sel[k+1:])
            rem=(D&(m==0)).astype(np.float32)
            g=((R @ rem)*Cc).sum(1)
            p=int(np.argmax(g))
            old=((R[sel[k]] @ rem)*Cc[sel[k]]).sum()
            if g[p]>old+0.5: sel[k]=p; improved=True
    val=int((D&(cover(sel)>0)).sum())
    if val>best: best=val; bestsel=[int(el[p]) for p in sel]; print('best',best,'t %.0f'%(time.time()-t0),flush=True)
print('|D|',nD,'need',need,'LS best',best,'boxes',bestsel)

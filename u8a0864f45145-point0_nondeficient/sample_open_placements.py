# w2 12-25 8a0864f45145: rigorous extra-box enumeration (points with kmax <= 2 only) on a sample of the open placement pairs
import pickle, random, sys, time
exec(open('enum_extra_boxes_placement.py').read().split("cfg=[(268509698")[0])
OP=pickle.load(open('open_placements.pkl','rb'))
R=random.Random(int(sys.argv[1])); samp=R.sample(OP,min(int(sys.argv[2]),len(OP)))
K=108.46; t0=time.time(); res={'closed':0,'open':0}; TR={}
def BQof(q):
    if q not in TR:
        BQ=[tr_box(c,r,q//5,q%5) for c,r in B0]
        TR[q]=(BQ,np.array([[b[0]>>j&1 for j in range(30)] for b in BQ],dtype=bool),np.array([pc(b[1]) for b in BQ]))
    return TR[q]
for gap,TP,out,cfg in samp:
    if time.time()-t0>250: break
    rows=[set(q for q in range(25) if r>>q&1) for c,r in cfg]
    CT=sum(1<<j for j in range(30) if not any(inc(p,j) for p in TP))
    def hg(Z): return K*sum(1/len(R_-Z)-1/len(R_) for R_ in rows if R_-Z)
    Z=set(out)
    for q in sorted(set().union(*rows)-{0}-Z):
        if hg(Z)>=gap: break
        known=[c for c,r in cfg if r>>q&1]+([CT] if q in TP else [])
        sk=sum(1/pc(r) for c,r in cfg if r>>q&1)+(1/3 if q in TP else 0)
        nb=len(known); kmax=5-nb; kmin=max(4-nb,0)
        if kmax>=3: continue
        miss=sum(1<<j for j in range(30) if not inc(q,j)); cov=0
        for c in known: cov|=c
        U=[j for j in range(30) if (miss&~cov)>>j&1]
        if kmax<1:
            if U: Z.add(q)
            continue
        BQ,CM,RW=BQof(q); best=None
        if kmin==0 and not U: best=10000*sk+2000*piq(q,known)
        if kmin<=1:
            c1=(np.all(CM[:,U],axis=1) if U else np.ones(len(BQ),bool))&(10000*(sk+1/RW)<6720)
            for i in np.nonzero(c1)[0]:
                f=10000*(sk+1/RW[i])+2000*piq(q,known+[BQ[i][0]]); best=f if best is None else min(best,f)
        if kmax>=2 and U:
            ok1=CM[:,U[0]]&(10000*(sk+1/RW+1/20)<6720)
            for i1 in np.nonzero(ok1)[0]:
                rest=[j for j in U if not CM[i1,j]]
                cand=(np.all(CM[:,rest],axis=1) if rest else np.ones(len(BQ),bool))&(10000*(sk+1/RW[i1]+1/RW)<6720)
                for i2 in np.nonzero(cand)[0]:
                    f=10000*(sk+1/RW[i1]+1/RW[i2])+2000*piq(q,known+[BQ[i1][0],BQ[i2][0]]); best=f if best is None else min(best,f)
        if best is None or best>=6720: Z.add(q)
    res['closed' if hg(Z)>=gap else 'open']+=1
print('sample',sys.argv[2],'evaluated',sum(res.values()),res,'%.0fs'%(time.time()-t0))

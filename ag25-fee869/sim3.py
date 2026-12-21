"""Exact simulation of the planned Lean search (rows high index first, slots with symmetry)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inst import *
def pc(x): return bin(x).count('1')
def prep(n, order='needs'):
    I=setup(n); S=I['S']; ns=len(S)
    rows=[]
    for r,i in enumerate(S):
        f=I['rows'][r]
        if i in I['pin']: f=(f&~(1<<I['pin'][i]))|(1<<30)
        rows.append((i,ZR[i],f))
    # DFS processes data row index n-1 first; sort so that the first processed has most needs
    if order=='needs': rows.sort(key=lambda x: pc(x[2]))   # last = most needs = processed first
    return I, rows
def good(x): return x&(x-1)==0
def run(n, order='needs'):
    I,rows=prep(n,order); nr=len(rows)
    st=dict(nodes=0,leaves=0,rowchecks=0)
    def covr(r,sl):
        c=0
        for P,C in sl:
            if P>>r&1: c|=C
        return c
    def check(done,sl):
        for r,N in done:
            st['rowchecks']+=1
            if not good(N^(N&covr(r,sl))): return False
        return True
    def search(m,done,sl):
        st['nodes']+=1
        if m==0: return True
        b=m-1; Z=rows[b][1]; N=rows[b][2]; done2=[(b,N)]+done
        def pick(i,pP,pb,acc):
            if i==len(sl):
                st['leaves']+=1
                return check(done2,acc) and search(b,done2,acc)
            P,C=sl[i]
            allow1 = not (P==pP and not pb)
            if allow1 and pick(i+1,P,True,acc+[(P+(1<<b),C&Z)]): return True
            return pick(i+1,P,False,acc+[(P,C)])
        return pick(0,0,True,[])
    res=search(nr,[],[(0,F30)]*6)
    return res,st
if __name__=='__main__':
    import time
    for n in map(int,sys.argv[2:]):
        t=time.time(); print(n, run(n,sys.argv[1]), round(time.time()-t,1), flush=True)

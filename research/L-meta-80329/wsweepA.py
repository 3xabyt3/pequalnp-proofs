"""Window replacement (w gates -> w-1) over a 15-gate circuit for A' (rows 0..5, cols 6..10). Stops at first verified SAT."""
import sys, os, time, subprocess, tempfile, ast
from multiprocessing import Pool
import windowA as W
M=11534680834
def ev(G,o):
    for u in range(6):
        for v in range(5):
            w=[i==u for i in range(6)]+[j==v for j in range(5)]
            for op,a,b in G: w.append((w[a] and w[b]) if op=='AND' else (w[a] or w[b]))
            if w[o]!=bool(M>>(6*u+v)&1): return False
    return True
G=ast.literal_eval(open(sys.argv[1]).read()); OUT=11+len(G)-1
def solve(a):
    w,S,tlim=a
    _,reach=W.windows(G,1); nv,cl,meta=W.encode(G,S,reach,OUT)
    fd,f=tempfile.mkstemp(suffix='.cnf',dir='tmpw'); os.close(fd)
    with open(f,'w') as fh:
        fh.write(f"p cnf {nv} {len(cl)}\n"); fh.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
    t0=time.time(); r=subprocess.run(['cadical','-q','-t',str(tlim),f],capture_output=True,text=True); os.remove(f)
    o='\n'+r.stdout; dt=time.time()-t0
    if '\ns SATISFIABLE' in o:
        tv={int(t) for l in r.stdout.split('\n') if l.startswith('v') for t in l.split()[1:] if int(t)>0}
        nG,oo=W.decode(G,meta,tv,OUT); H,ho=W.normalize(nG,oo)
        return (w,sorted(S),'SAT',dt,(H,ho,ev(H,ho)))
    return (w,sorted(S),'UNSAT' if '\ns UNSATISFIABLE' in o else 'UNKNOWN',dt,None)
if __name__=='__main__':
    wmin,wmax,tlim,workers,log=int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),sys.argv[6]
    os.makedirs('tmpw',exist_ok=True); tasks=[]
    for w in range(wmin,wmax+1):
        ws,_=W.windows(G,w); tasks+=[(w,S,tlim) for S in ws]; print('w',w,len(ws),flush=True)
    L=open(log,'a'); cnt={}
    with Pool(workers) as p:
        for w,S,st,dt,ex in p.imap_unordered(solve,tasks):
            cnt[st]=cnt.get(st,0)+1; L.write(f"w={w} {st} {dt:.1f}s S={S}\n"); L.flush()
            if st=='SAT':
                print('SAT',w,S,ex,flush=True); open('FOUND14.txt','w').write(repr(ex))
                if ex[2] and len(ex[0])<len(G): p.terminate(); break
    print(cnt,flush=True)

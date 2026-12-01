"""Run window replacement over circuits and sizes on a worker pool; stop at the first SAT (verified)."""
import sys, os, time, subprocess, random, tempfile
from multiprocessing import Pool
import window as W
from ev import ev
def job(args):
    name, G, S, w, tlim = args
    _, reach = W.windows.__wrapped__(G) if False else (None, None)
    return None
def solve(args):
    name, w, S, tlim = args
    G=W.load(name+'27.txt' if not name.endswith('.txt') else name)
    _,reach=W.windows(G,1)
    nvars,cl,meta=W.encode(G,S,reach,n_out(G))
    fd,f=tempfile.mkstemp(suffix='.cnf',dir='tmp'); os.close(fd)
    with open(f,'w') as fh:
        fh.write(f"p cnf {nvars} {len(cl)}\n")
        for c in cl: fh.write(' '.join(map(str,c))+' 0\n')
    t0=time.time()
    try:
        r=subprocess.run(['cadical','-q','-t',str(tlim),f],capture_output=True,text=True)
        outp=r.stdout
    finally: os.remove(f)
    dt=time.time()-t0
    if '\ns SATISFIABLE' in '\n'+outp:
        tv={int(t) for l in outp.split('\n') if l.startswith('v') for t in l.split()[1:] if int(t)>0}
        newG,o=W.decode(G,meta,tv,n_out(G))
        return (name,w,sorted(S),'SAT',dt,(newG,o,ev(newG,o)))
    if '\ns UNSATISFIABLE' in '\n'+outp: return (name,w,sorted(S),'UNSAT',dt,None)
    return (name,w,sorted(S),'UNKNOWN',dt,None)
def n_out(G): return 16+len(G)-1
if __name__=='__main__':
    names=sys.argv[1].split(','); wmin,wmax=int(sys.argv[2]),int(sys.argv[3]); tlim=int(sys.argv[4]); workers=int(sys.argv[5])
    lim=int(sys.argv[6]) if len(sys.argv)>6 else None
    os.makedirs('tmp',exist_ok=True)
    tasks=[]
    for w in range(wmin,wmax+1):
        for nm in names:
            G=W.load(nm+'27.txt'); ws,_=W.windows(G,w)
            tasks += [(nm,w,S,tlim) for S in ws]
    if lim: random.seed(1); tasks=random.sample(tasks,lim)
    log=open(f'sweep_{wmin}_{wmax}.log','a'); cnt={}
    print(len(tasks),'tasks',flush=True)
    with Pool(workers) as p:
        for res in p.imap_unordered(solve,tasks):
            nm,w,S,st,dt,extra=res
            cnt[st]=cnt.get(st,0)+1
            log.write(f"{nm} w={w} {st} {dt:.1f}s S={S}\n"); log.flush()
            if st=='SAT':
                newG,o,ok=extra
                open('FOUND26.txt','w').write(repr((newG,o,ok,nm,S)))
                print('SAT',nm,w,S,'verified',ok,len(newG),flush=True)
                if ok: p.terminate(); break
    print(cnt,flush=True)

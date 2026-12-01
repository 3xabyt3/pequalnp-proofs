"""Plateau walk for L-meta-25014: rewrite a small window of a 27 into a different same-size window
(some new gate computes a function no old window gate computes), then try to save a gate in the new
circuit around the changed gates. All circuits verified on the 64 promise rows. Stops at a verified <=26."""
import sys, os, time, random, subprocess, tempfile
from multiprocessing import Pool
import window as W
from ev import ev
n=16
def vecs(G):
    R=W.rowsvals(G); return [tuple(r[0][x] for r in R) for x in range(n+len(G))]
def run(G,S,k,newfunc,tlim):
    out=n+len(G)-1; _,reach=W.windows(G,1)
    nv,cl,meta=W.encode(G,S,reach,out,kk=k,newfunc=newfunc)
    fd,f=tempfile.mkstemp(suffix='.cnf',dir='tmp'); os.close(fd)
    with open(f,'w') as fh:
        fh.write(f"p cnf {nv} {len(cl)}\n")
        for c in cl: fh.write(' '.join(map(str,c))+' 0\n')
    t0=time.time()
    try: o=subprocess.run(['cadical','-q','-t',str(tlim),f],capture_output=True,text=True).stdout
    finally: os.remove(f)
    dt=time.time()-t0
    if '\ns SATISFIABLE' in '\n'+o:
        tv={int(t) for l in o.split('\n') if l.startswith('v') for t in l.split()[1:] if int(t)>0}
        H,oo=W.normalize(*W.decode(G,meta,tv,out))
        return 'SAT',dt,H,oo
    return ('UNSAT' if '\ns UNSATISFIABLE' in '\n'+o else 'UNKNOWN'),dt,None,None
def job(a):
    kind,cid,G,S,tlim=a
    k=len(S) if kind=='move' else len(S)-1
    st,dt,H,o=run(G,sorted(S),k,kind=='move',tlim)
    ok=ev(H,o) if H is not None else None
    return kind,cid,sorted(S),st,dt,H,o,ok
if __name__=='__main__':
    tlim_r,tlim_m,workers,hours=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
    random.seed(7); os.makedirs('tmp',exist_ok=True)
    log=open('plateau.log','a'); T_end=time.time()+hours*3600
    circs={}; keys=set(); order=[]
    def add(G,parent,changed):
        key=frozenset(vecs(G)[n:])
        if key in keys: return None
        keys.add(key); cid=len(order); order.append(cid); circs[cid]=G
        open(f'plat/c{cid}.txt','w').write(''.join(f"w {op} {a} {b}\n" for op,a,b in G))
        log.write(f"NEW c{cid} from {parent} gates={len(G)} changed={sorted(changed)}\n"); log.flush()
        return cid
    os.makedirs('plat',exist_ok=True)
    for nm in ['a','seppo','fabnil','zhao']: add(W.load(nm+'27.txt'),nm,[])
    q=[]  # pending jobs
    def moves_for(cid):
        G=circs[cid]; js=[]
        for w in (3,4,5):
            ws,_=W.windows(G,w); random.shuffle(ws); js+= [('move',cid,G,S,tlim_m) for S in ws[:40]]
        random.shuffle(js); return js
    def reds_for(cid,changed):
        G=circs[cid]; js=[]
        for w in range(2,7):
            ws,_=W.windows(G,w); js+= [('red',cid,G,S,tlim_r) for S in ws if S & changed]
        return js
    for cid in list(order): q+=moves_for(cid)
    random.shuffle(q)
    if len(sys.argv)>5:
        import ast; nm2id={'a':0,'seppo':1,'fabnil':2,'zhao':3}
        for l in open(sys.argv[5]):
            if ' UNKNOWN ' in l:
                c=nm2id[l.split()[0]]; S=frozenset(ast.literal_eval(l.split('S=')[1]))
                q.insert(0,('red',c,circs[c],S,int(sys.argv[6])))
    cnt={}; pend=0; res_q=[]
    with Pool(workers) as p:
        def submit():
            global pend
        inflight=[]
        while (q or inflight) and time.time()<T_end:
            while q and len(inflight)<2*workers:
                inflight.append(p.apply_async(job,(q.pop(0),)))
            done=[r for r in inflight if r.ready()]
            if not done: time.sleep(0.5); continue
            for r in done:
                inflight.remove(r)
                kind,cid,S,st,dt,H,o,ok=r.get()
                cnt[(kind,st)]=cnt.get((kind,st),0)+1
                log.write(f"{kind} c{cid} w={len(S)} {st} {dt:.1f}s S={S}"+(f" -> {len(H)} gates ok={ok}" if H else '')+"\n"); log.flush()
                if st=='SAT' and ok and len(H)<=26:
                    open('FOUND26.txt','w').write(repr((H,o,ok,cid,S))); print('FOUND',len(H),flush=True)
                    p.terminate(); print(cnt); sys.exit(0)
                if st=='SAT' and ok and len(H)==27:
                    old=set(vecs(circs[cid])[n:]); V=vecs(H)
                    changed={n+i for i in range(len(H)) if V[n+i] not in old}
                    nid=add(H,f"c{cid}",changed)
                    if nid is not None:
                        q[:0]=reds_for(nid,changed); q+=moves_for(nid)
                if st=='SAT' and not ok:
                    log.write("BAD decode\n"); log.flush()
        print(cnt,len(order),'circuits',flush=True)
        log.write(f"END {cnt} circuits={len(order)}\n")

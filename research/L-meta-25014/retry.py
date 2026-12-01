"""Re-run windows that were UNKNOWN in a previous log, with the current (symmetry-broken) encoder."""
import sys, os, ast
from multiprocessing import Pool
import sweep as SW
if __name__=='__main__':
    src=sys.argv[1]; tlim=int(sys.argv[2]); workers=int(sys.argv[3]); outlog=sys.argv[4]
    tasks=[]
    for l in open(src):
        p=l.split()
        if p[2]=='UNKNOWN':
            tasks.append((p[0],int(p[1][2:]),ast.literal_eval(l.split('S=')[1]),tlim))
    os.makedirs('tmp',exist_ok=True); log=open(outlog,'a'); cnt={}
    print(len(tasks),'tasks',flush=True)
    with Pool(workers) as pl:
        for res in pl.imap_unordered(SW.solve,tasks):
            nm,w,S,st,dt,extra=res; cnt[st]=cnt.get(st,0)+1
            log.write(f"{nm} w={w} {st} {dt:.1f}s S={S}\n"); log.flush()
            if st=='SAT':
                newG,o,ok=extra
                open('FOUND26.txt','w').write(repr((newG,o,ok,nm,S)))
                print('SAT',nm,w,S,'verified',ok,len(newG),flush=True)
                if ok: pl.terminate(); break
    print(cnt,flush=True)

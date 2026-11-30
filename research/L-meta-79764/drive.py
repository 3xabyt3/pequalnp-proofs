import subprocess, sys, os, time, threading, queue, json
S='/tmp/claude-0/-root--claude-spares-spare-nyMMNY/369953da-46d5-4797-82b6-a65680176423/scratchpad/fable/lean'
LP=open(S+'/leanpath.txt').read().strip()
LEAN=os.path.expanduser('~/.elan/bin/lean')
LEVELS=[('Nat.xor x y',11),('Nat.add x y',13),('Nat.xor x y',7),('Nat.add x y',5),('Nat.xor x y',3)]
K=int(sys.argv[1]); buckets=[int(b) for b in sys.argv[2].split(',')]; PAR=int(sys.argv[3]); MEM=sys.argv[4]; TL=int(sys.argv[5])
def pred(cs):
    if not cs: return 'fun _ _ _ => true'
    return 'fun _ x y => '+' && '.join('Nat.beq (Nat.mod (%s) %d) %d'%(LEVELS[i][0],LEVELS[i][1],c) for i,c in enumerate(cs))
def run(r,cs):
    name='b%d_%d_%s'%(K,r,'_'.join(map(str,cs)) or 'all')
    fn=S+'/ad/'+name+'.lean'
    open(fn,'w').write('''import PEqualNP.Outside.L_meta_45600
namespace Probe
open PEqualNP.Outside.L_meta_45600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem probe : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (%s) [] (pr cut3 0) 0 %d 0 (2 ^ %d) 1 = false := by decide +kernel
end Probe
'''%(pred(cs),K,r))
    cmd=['systemd-run','--quiet','--scope','--collect','--slice=pequalnp.slice','-p','MemorySwapMax=0','-p','MemoryMax='+MEM,
         'bash','-c','cd /root/Downloads/pequalnp-proofs/lean && LEAN_PATH=%s/olean:%s /usr/bin/time -f "TIME %%U %%M" timeout %d %s -Dlinter.all=false %s'%(S,LP,TL,LEAN,fn)]
    t0=time.time(); p=subprocess.run(cmd,capture_output=True,text=True); dt=time.time()-t0
    out=p.stdout+p.stderr
    cpu=None; rss=None
    for line in out.splitlines():
        if line.startswith('TIME'):
            a=line.split(); cpu=float(a[1]); rss=int(a[2])
    ok=(p.returncode==0 and 'error' not in out)
    os.remove(fn)
    return ok,cpu,rss,dt,out[-300:] if not ok else ''
q=queue.Queue(); res=[]; lock=threading.Lock()
for r in buckets: q.put((r,()))
pending=[len(buckets)]
def worker():
    while True:
        try: r,cs=q.get(timeout=2)
        except queue.Empty:
            with lock:
                if pending[0]==0: return
            continue
        ok,cpu,rss,dt,err=run(r,cs)
        with lock:
            if ok:
                res.append((r,cs,cpu,rss)); print('OK',r,cs,'cpu',cpu,'rss',rss,flush=True)
            else:
                if 'error' in err and 'Killed' not in err and 'signal' not in err and dt<TL-5 and cpu is not None:
                    print('ERR',r,cs,err.replace('\n',' ')[:250],flush=True)
                elif len(cs)<len(LEVELS):
                    m=LEVELS[len(cs)][1]
                    for c in range(m): q.put((r,cs+(c,))); pending[0]+=1
                    print('SPLIT',r,cs,'after %.0fs'%dt,flush=True)
                else: print('FAIL',r,cs,flush=True)
            pending[0]-=1
ths=[threading.Thread(target=worker) for _ in range(PAR)]
for t in ths: t.start()
for t in ths: t.join()
tot=sum(c-1.4 for _,_,c,_ in res)
print('DONE pieces',len(res),'total search cpu (minus import) %.0f s'%tot,'max piece cpu',max(c for _,_,c,_ in res),'max rss',max(x for *_,x in res))
per={}
for r,cs,c,_ in res: per[r]=per.get(r,0)+c-1.4
print('per bucket',{r:round(v) for r,v in sorted(per.items())})
big=[(r,cs,c,x) for r,cs,c,x in res if c>8]
print('pieces >8s:',len(big))

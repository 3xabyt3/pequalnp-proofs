"""Re-split timed-out cubes of a syn12b instance on the second gate and solve the subcubes on the fly
(each subcube CNF is written, solved and deleted; at most `workers` exist at once).
usage: refine_run.py inst.cnf cubes.log tlim workers out.log"""
import sys,pickle,os,re,subprocess,multiprocessing as mp,time
f,logf,T,W,outlog=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
n,L,R,OP,NT,N=pickle.load(open(f+'.map','rb')); s=len(L)
def first(tag):
    m=re.fullmatch(r'not(\d+)',tag)
    if m: return [NT[0],L[0][int(m.group(1))]]
    a,b,op=tag.split('_'); return [L[0][int(a)],R[0][int(b)],OP[0] if op=='and' else -OP[0]]+([-NT[0]] if NT[0] else [])
outs={'oand':[OP[s-1]]+([-NT[s-1]] if NT[s-1] else []),'oor':[-OP[s-1]]+([-NT[s-1]] if NT[s-1] else []),'onot':[NT[s-1]] if NT[s-1] else []}
second=[]
for a in range(n+1):
    for b in range(a+1,n+1):
        for o,nm in ((OP[1],'and'),(-OP[1],'or')):
            second.append((f"{a}_{b}_{nm}",[L[1][a],R[1][b],o]+([-NT[1]] if NT[1] else [])))
if NT[1]:
    for a in range(n+1): second.append((f"not{a}",[NT[1],L[1][a]]))
jobs=[]
for line in open(logf):
    if 'UNKNOWN' not in line: continue
    name=os.path.basename(line.split()[1])[2:-4]; fp,op=name.rsplit('_',1)
    for sn,su in second: jobs.append((f"{name}__{sn}",first(fp)+outs[op]+su))
done=set()
if os.path.exists(outlog):
    for l in open(outlog): done.add(l.split()[1])
jobs=[j for j in jobs if j[0] not in done]
head,body=open(f).read().split('\n',1); _,_,nv,nc=head.split()
tmpdir=os.path.join(os.path.dirname(os.path.abspath(outlog)),'rtmp'); os.makedirs(tmpdir,exist_ok=True)
def solve(job):
    name,us=job; p=os.path.join(tmpdir,name+'.cnf')
    with open(p,'w') as h: h.write(f"p cnf {nv} {int(nc)+len(us)}\n"); h.write(''.join(f"{u} 0\n" for u in us)); h.write(body)
    r=subprocess.run(['cadical','-q','-t',str(T),p],capture_output=True,text=True).stdout
    os.remove(p)
    st='SATISFIABLE' if '\ns SATISFIABLE' in '\n'+r else ('UNSATISFIABLE' if 'UNSATISFIABLE' in r else 'UNKNOWN')
    if st=='SATISFIABLE': open(outlog+'.'+name+'.model','w').write(r)
    return name,st
print(len(jobs),'subcubes to run',flush=True)
with mp.Pool(W) as pool, open(outlog,'a') as lg:
    for name,st in pool.imap_unordered(solve,jobs):
        lg.write(f"{time.strftime('%H:%M:%S')} {name} {st}\n"); lg.flush()
        if st=='SATISFIABLE': print('SAT',name,flush=True); pool.terminate(); break
print('done',flush=True)

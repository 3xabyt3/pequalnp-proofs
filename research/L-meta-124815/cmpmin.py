# compare minimum sizes from syn12 (old, patched for table arg) and syn12b on small random tables
import random,subprocess,sys,os
random.seed(int(sys.argv[1])); nots=int(sys.argv[2])
def solve(enc,N,s):
    f=f'/tmp/cmp_{os.getpid()}.cnf'
    if enc=='b': subprocess.run(['python3','syn12b.py',str(N),str(s),str(nots),f],capture_output=True)
    else: subprocess.run(['python3','syn12old.py',str(N),str(s),str(nots),f],capture_output=True)
    r=subprocess.run(['cadical','-q','-t','120',f],capture_output=True,text=True).stdout
    return 'SAT' if 's SATISFIABLE' in r else ('UNSAT' if 'UNSAT' in r else 'UNK')
for t in range(4):
    cells=random.sample(range(36),random.randint(3,6)); N=sum(1<<c for c in cells)
    res={}
    for enc in ('a','b'):
        m=None
        for s in range(1,9):
            r=solve(enc,N,s)
            if r=='SAT': m=s; break
            if r=='UNK': m='?>%d'%s; break
        res[enc]=m
    print(N,res,'AGREE' if res['a']==res['b'] else 'DIFF',flush=True)

"""plan_b.py stage  -- stage 'heavy': list heavy states (for the third-level length pass); stage 'plan': write plan12.json
Reads phaseA/times.log (KT <LIST>_<i> Bool.true <ms>) and phaseA/len3.log (KT LEN3B_<LIST>_<i> <n> <ms>)."""
import sys,json,math,re,os
W=os.path.dirname(os.path.abspath(__file__))
LEN={"BB":1067,"BU":64,"UB":568,"UU":72}
HEAVY=20.0      # seconds: states above this are refuted through their third-level kids
PIECE=10.0      # target seconds per third-level decide
GROUP=15.0      # light states are grouped into one decide up to this many seconds
TARGET=520.0    # estimated seconds of kernel work per part (about 8.2 min wall with start-up)
t={}
for l in open(W+'/phaseA/times.log'):
    p=l.split()
    if len(p)==4 and p[0]=='KT' and re.fullmatch(r'(BB|BU|UB|UU)_\d+',p[1]):
        assert p[2]=='Bool.true',l
        n,i=p[1].split('_'); t[(n,int(i))]=int(p[3])/1000
missing=[(n,i) for n in LEN for i in range(LEN[n]) if (n,i) not in t]
if sys.argv[1]=='status':
    print('timed',len(t),'missing',len(missing),'total h',round(sum(t.values())/3600,2),'heavy',sum(1 for v in t.values() if v>HEAVY)); sys.exit()
assert not missing,missing[:10]
heavy=[k for k,v in t.items() if v>HEAVY]
if sys.argv[1]=='heavy':
    for n,i in sorted(heavy): print(f"LEN3:{n}:{i}")
    sys.exit()
lb={};lu={}
for l in open(W+'/phaseA/len3.log'):
    p=l.split()
    if len(p)==4 and p[1].startswith('LEN3'):
        kind,n,i=p[1].split('_'); (lb if kind=='LEN3B' else lu)[(n,int(i))]=int(p[2])
plan={"BB":[],"BU":[],"UB":[],"UU":[],"sub":{},"est":{}}
for n in ("BB","BU","UB","UU"):
    cases=[]; cur=[]; cur_est=0.0; start=0
    def flush(end,last=False):
        global cur,cur_est,start
        name=f"{n}_{start}"; plan[n].append([start,None if last else end-start]); plan["sub"][name]=cur; plan["est"][name]=round(cur_est,1)
        cur=[]; cur_est=0.0; start=end
    i=0; grp=None; grp_t=0.0
    def close_group():
        global grp,grp_t,cur
        if grp is not None: cur.append([grp[0],grp[1]]); grp=None; grp_t=0.0
    while i<LEN[n]:
        ti=t[(n,i)]
        if ti>HEAVY:
            m=math.ceil(ti/PIECE); B=lb[(n,i)]; U=lu[(n,i)]
            cb=max(1,math.ceil(B/m)); cu=max(1,math.ceil(U/max(1,math.ceil(m/3))))
            npieces=math.ceil(B/cb if B else 1)+math.ceil(U/cu if U else 1)+1
            est=ti+1.4*npieces
            item=("deep",["deep",i,B,U,cb,cu],est)
        else:
            item=("light",i,ti)
        if cur_est+ (0 if grp is None else 0)+item[2] + (1.4 if item[0]=='light' and grp is None else 0) > TARGET and (cur or grp is not None):
            close_group(); flush(i)
        if item[0]=='deep':
            close_group(); cur.append(item[1]); cur_est+=item[2]
        else:
            if grp is not None and grp_t+ti<=GROUP: grp=[grp[0],grp[1]+1]; grp_t+=ti; cur_est+=item[2]
            else:
                close_group(); grp=[i,1]; grp_t=ti; cur_est+=item[2]+1.4
        i+=1
    close_group()
    # last case is open-ended: its last piece must run to the end of the list
    last=cur[-1]
    if last[0]=='deep': cur.append([LEN[n],None])
    else: cur[-1]=[last[0],None]
    flush(LEN[n],last=True)
json.dump(plan,open(W+'/plan12.json','w'))
ests=list(plan["est"].values())
print('cases',len(ests),'est total h',round(sum(ests)/3600,2),'max est s',max(ests),'per list',{n:len(plan[n]) for n in ("BB","BU","UB","UU")})

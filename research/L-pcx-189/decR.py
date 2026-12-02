"""Decode a res2enc model and re-check every derived line against the Res(2) rules (newest last). usage: decR.py inst.cnf model"""
import sys,pickle
terms,ax,X,info,A,N=pickle.load(open(sys.argv[1]+'.map','rb'))
m=set(int(t) for l in open(sys.argv[2]) if l.startswith('v') for t in l.split()[1:] if int(t)>0)
lines=[frozenset(terms[k] for k in range(len(terms)) if X[i][k] in m) for i in range(N)]
neg=lambda l:(l[0],not l[1])
def s(l): return ('' if l[1] else '~')+'p%d%d'%l[0]
show=lambda L:' | '.join('&'.join(map(s,sorted(t))) for t in L) or 'EMPTY'
ok=True; out=[]
for idx,d in enumerate(range(A,N)):
    sc,sd,opts,sel=info[idx]
    c=[j for j,v in enumerate(sc) if v in m][0]; e=[j for j,v in enumerate(sd) if v in m][0]
    o=[o for o,v in zip(opts,sel) if v in m][0]; C,D=lines[c],lines[e]
    if o[0]=='cl': T=frozenset([o[1]])
    elif o[0] in ('cp','cut'): T=o[1]
    if o[0] in('cl','cp','cut'):
        good = T in C and all(frozenset([neg(l)]) in D for l in T)
        R=(C-{T})|(D-{frozenset([neg(l)]) for l in T})
    else:
        a,b=o[1]; T1,T2=frozenset([a]),frozenset([b]); good=T1 in C and T2 in D
        R=(C-{T1})|(D-{T2})|{T1|T2}
    good = good and R==lines[d] and all(len(t)<=2 for t in R); ok&=good
    out.append((d,c,e,o[0],lines[d]))
    print(d, o[0], 'from', c, e, show(lines[d]), '' if good else 'BAD')
print('final empty:', len(lines[-1])==0, 'all ok:', ok)
pickle.dump((lines,out),open(sys.argv[2]+'.proof','wb'))

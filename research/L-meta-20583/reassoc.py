import re, json, collections
g=[(a=='true',int(b),int(c)) for a,b,c in re.findall(r'\((true|false),(\d+),(\d+)\)',open('c1477.md').read())]
S=[1<<i for i in range(256)]; fin=set(); kids={}
for k,(op,a,b) in enumerate(g):
    w=256+k
    if not op or a in fin or b in fin: fin.add(w); S.append(0); continue
    S.append(S[a]|S[b]); kids[w]=(a,b)
uses=collections.Counter()
for k,(op,a,b) in enumerate(g): uses[a]+=1; uses[b]+=1
have=set(S[:256])|{S[w] for w in kids}
hits=0
for c,(x,y) in kids.items():
    for w,z in ((x,y),(y,x)):
        if w in kids and uses[w]==1:
            a,b=kids[w]
            for p,q in ((a,b),(b,a)):
                if (S[q]|S[z]) in have or (S[q]|S[z])==S[z]: hits+=1
# also: any gate whose set equals union of two existing sets where one input has fanout 1 elsewhere
print('reassociation savings found',hits)

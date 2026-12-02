import re, json, itertools
g=[(a=='true',int(b),int(c)) for a,b,c in re.findall(r'\((true|false),(\d+),(\d+)\)',open('c1477.md').read())]
S=[1<<i for i in range(256)]
fin=set()
for k,(op,a,b) in enumerate(g):
    w=256+k
    if op and (a in fin or b in fin): fin.add(w); S.append(0); continue
    if op: S.append(S[a]|S[b])
    else: fin.add(w); S.append(0)
union=[S[256+k] for k,(op,a,b) in enumerate(g) if op and (256+k) not in fin]
targets=set(json.load(open('targets.json')) and [sum(1<<x for x in t) for t in json.load(open('targets.json'))['targets']])
F=set(union); print('union wires',len(union),'distinct',len(F))
sing={1<<i for i in range(256)}
def formable(m, Fam):
    # m = a|b with a,b in Fam ∪ singletons, a,b proper subsets
    subs=[x for x in Fam if x!=m and x & ~m == 0] + [s for s in sing if s & m]
    ss=set(subs)
    for a in subs:
        rest = m & ~a
        # need b subset of m covering rest
        for b in subs:
            if b & rest == rest: return True
    return False
removable=[]
for w in F:
    if w in targets: continue
    G=F-{w}
    deps=[m for m in G if (w & ~m)==0 and m!=w]
    if all(formable(m,G) for m in deps): removable.append(w)
print('single removable',len(removable))

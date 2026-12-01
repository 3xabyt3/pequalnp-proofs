"""Exhaustive window replacement for the L-meta-25014 promise matrix.
A window S = connected (undirected), convex set of w gates of a valid circuit. Replace S by w-1 new gates
reading any wire that is not in S and not downstream of S; every read of an S wire by a downstream gate
(and the output, if in S) is re-selected among new gates and allowed wires. Only the final output is
judged, on the 64 one-a-side inputs. SAT => a circuit with one gate fewer."""
import sys, itertools as it
MASK=14500150567228511850; n=16
def load(f): return [(l.split()[1],int(l.split()[2]),int(l.split()[3])) for l in open(f) if l.strip()]
def rowsvals(G):
    R=[]
    for u in range(8):
        for v in range(8):
            w=[i==u for i in range(8)]+[j==v for j in range(8)]
            for op,a,b in G: w.append((w[a] and w[b]) if op=='AND' else (w[a] or w[b]))
            R.append((w, bool(MASK>>(8*u+v)&1)))
    return R
def windows(G, w):
    N=n+len(G); kids={x:set() for x in range(N)}; par={x:set() for x in range(N)}
    for k,(op,a,b) in enumerate(G):
        g=n+k; par[g]|={a,b}; kids[a].add(g); kids[b].add(g)
    adj={g:{x for x in par[g]|kids[g] if x>=n} for g in range(n,N)}
    reach={}
    for g in reversed(range(N)):
        reach[g]=set(kids[g]).union(*[reach[c] for c in kids[g]]) if kids[g] else set()
    seen=set(); out=[]
    def grow(S, ext, vmin):
        if len(S)==w:
            fs=frozenset(S)
            if fs in seen: return
            seen.add(fs)
            # convex: no path leaving S and re-entering
            outside=set().union(*[reach[s] for s in S])-S
            if any(reach[o]&S for o in outside): return
            out.append(fs); return
        ext=set(ext)
        while ext:
            x=ext.pop()
            grow(S|{x}, ext|{y for y in adj[x] if y>vmin and y not in S and y not in ext}, vmin)
    for v in range(n,N): grow({v},{y for y in adj[v] if y>v},v)
    return out, reach
def encode(G, S, reach, out, kk=None, newfunc=False):
    N=n+len(G); S=sorted(S); Sset=set(S)
    down=set().union(*[reach[s] for s in S])-Sset
    A=[x for x in range(N) if x not in Sset and x not in down]
    D=sorted(down)
    R=rowsvals(G)
    # exact: wires with the same 64-row vector are interchangeable as new-gate inputs
    seenv={}; Asel=[]
    for x in A:
        key=tuple(r[0][x] for r in R)
        if key not in seenv: seenv[key]=x; Asel.append(x)
    nv=[0]; cl=[]
    def new(): nv[0]+=1; return nv[0]
    def eo(vs):
        cl.append(list(vs)); prev=None
        for v in vs:
            t=new(); cl.append([-v,t])
            if prev is not None: cl.append([-prev,t]); cl.append([-v,-prev])
            prev=t
    k=len(S)-1 if kk is None else kk
    allnv=[]
    # new gate t reads from A (indices) or new gates < t ; options list of ('a',x) / ('n',j)
    sel=[]; OP=[]
    for t in range(k):
        opts=[('a',x) for x in Asel]+[('n',j) for j in range(t)]
        L={o:new() for o in opts}; Rr={o:new() for o in opts}
        eo(list(L.values())); eo(list(Rr.values())); sel.append((L,Rr)); OP.append(new())
        # symmetry: left input strictly before right input
        rk={o:i for i,o in enumerate(opts)}
        for o1,v1 in L.items():
            for o2,v2 in Rr.items():
                if rk[o2]<=rk[o1]: cl.append([-v1,-v2])
    # symmetry: if new gate t+1 does not read new gate t, then rank(right(t)) <= rank(right(t+1))
    for t in range(k-1):
        L1,R1=sel[t]; L2,R2=sel[t+1]
        rk1={o:i for i,o in enumerate(R1)}
        for o2,v2 in R2.items():
            if o2==('n',t) or o2 not in rk1: continue
            for o1,v1 in R1.items():
                if rk1[o1]>rk1[o2]:
                    cl.append([-v2,-v1, L2[('n',t)]] if ('n',t) in L2 else [-v2,-v1])
    # remapped reads: for each downstream gate input that lies in S, and the output if in S
    remap={}
    for g in D+([out] if out in Sset else []):
        ins=[out] if g==out and out in Sset else list(G[g-n][1:])
        for p,x in enumerate(ins):
            if x in Sset:
                opts=[('a',y) for y in Asel]+[('n',j) for j in range(k)]
                m={o:new() for o in opts}; eo(list(m.values())); remap[(g,p)]=m
    for vals,y in R:
        nvv=[new() for _ in range(k)]; dv={g:new() for g in D}; allnv.append((nvv,vals))
        def lit(o,pos):
            if o[0]=='a': return vals[o[1]]==pos
            return nvv[o[1]] if pos else -nvv[o[1]]
        def add(c):
            r=[]
            for l in c:
                if l is True: return
                if l is False: continue
                r.append(l)
            cl.append(r)
        def selval(m):
            a=new()
            for o,v in m.items():
                add([-v,lit(o,True),-a]); add([-v,lit(o,False),a])
            return a
        def gate(o,v,a,b):
            # o literal: True=AND ; a,b,v literals (ints) 
            if o is True: cl.extend([[-v,a],[-v,b],[v,-a,-b]])
            elif o is False: cl.extend([[v,-a],[v,-b],[-v,a,b]])
            else: cl.extend([[-o,-v,a],[-o,-v,b],[-o,v,-a,-b],[o,v,-a],[o,v,-b],[o,-v,a,b]])
        for t in range(k):
            L,Rr=sel[t]; gate(OP[t],nvv[t],selval(L),selval(Rr))
        def fixedlit(x):
            T=new(); cl.append([T] if vals[x] else [-T]); return T
        for g in D:
            op,a,b=G[g-n]; ins=[]
            for p,x in enumerate((a,b)):
                if x in Sset: ins.append(selval(remap[(g,p)]))
                elif x in dv: ins.append(dv[x])
                else: ins.append(fixedlit(x))
            gate(op=='AND',dv[g],ins[0],ins[1])
        if out in Sset: o=selval(remap[(out,0)])
        elif out in dv: o=dv[out]
        else: o=None
        if o is None: raise Exception('output not affected')
        cl.append([o] if y else [-o])
    if newfunc:
        # some new gate computes a 64-row vector equal to no original window gate
        es=[new() for _ in range(k)]; cl.append(list(es))
        for t in range(k):
            for s_ in S:
                cl.append([-es[t]]+[(nvv[t] if not vals[s_] else -nvv[t]) for nvv,vals in allnv])
    meta=dict(S=S,A=A,D=D,k=k,sel=sel,OP=OP,remap=remap)
    return nv[0],cl,meta
def normalize(newG,o):
    need=set(); st=[o]
    while st:
        x=st.pop()
        if x>=n and x not in need: need.add(x); st+= [newG[x-n][1],newG[x-n][2]]
    ren={i:i for i in range(n)}; H=[]
    for i,(op,a,b) in enumerate(newG):
        g=n+i
        if g in need: H.append((op,ren[a],ren[b])); ren[g]=n+len(H)-1
    return H, ren[o]
def decode(G, meta, model, out):
    tv=model; S=set(meta['S']); A=meta['A']; D=meta['D']; k=meta['k']
    pick=lambda m: [o for o,v in m.items() if v in tv][0]
    newG=[]; wid={}
    for x in A:
        if x<n: wid[('a',x)]=x
    for x in A:
        if x>=n:
            op,a,b=G[x-n]; newG.append((op,wid[('a',a)],wid[('a',b)])); wid[('a',x)]=n+len(newG)-1
    for t in range(k):
        L,Rr=meta['sel'][t]; a=wid[pick(L)]; b=wid[pick(Rr)]
        newG.append(('AND' if meta['OP'][t] in tv else 'OR',a,b)); wid[('n',t)]=n+len(newG)-1
    dw={}
    for g in D:
        op,a,b=G[g-n]; ins=[]
        for p,x in enumerate((a,b)):
            if x in S: ins.append(wid[pick(meta['remap'][(g,p)])])
            elif x in dw: ins.append(dw[x])
            else: ins.append(wid[('a',x)])
        newG.append((op,ins[0],ins[1])); dw[g]=n+len(newG)-1
    o=wid[pick(meta['remap'][(out,0)])] if out in S else dw[out]
    return newG,o
if __name__=='__main__':
    G=load(sys.argv[1])
    for w in range(2,int(sys.argv[2])+1):
        ws,_=windows(G,w); print(w,len(ws))

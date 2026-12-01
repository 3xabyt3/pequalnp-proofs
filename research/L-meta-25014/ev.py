import sys
M=14500150567228511850
def ev(gates,out):
    ok=True
    for u in range(8):
        for v in range(8):
            w=[i==u for i in range(8)]+[j==v for j in range(8)]
            for op,a,b in gates: w.append((w[a] and w[b]) if op=='AND' else (w[a] or w[b]))
            ok &= w[out]==bool(M>>(8*u+v)&1)
    return ok
if __name__=='__main__':
    g=[(l.split()[1],int(l.split()[2]),int(l.split()[3])) for l in open(sys.argv[1]) if l.strip()]
    print('correct:',ev(g,15+len(g)),'gates',len(g))

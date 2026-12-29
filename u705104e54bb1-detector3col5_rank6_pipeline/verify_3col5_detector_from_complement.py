# tool: verify_3col5_detector_from_complement
# in: file of lines "edge r0 .. r8" (complement form, C = diag(0_k, I_{9-k}), rows as 9-bit ints, all 10 edges); --corank k (default 3)
# out: original-form detector B_e = M^-1 B'_e (M = C + sum B'_e), full check over all 1024 x of det(I + sum x_e B_e) = [K5 restricted to x is 3-colourable],
#      ranks, then a conjugation making (B 0) 0 0 = 0 (and one with != 0); prints the matrices as Lean-ready 0/1 rows
# by: w2 2026-12-29 (705104e54bb1 / 2602e188daf3)
import sys, itertools
E=[(i,j) for i in range(5) for j in range(i+1,5)]
def rows2mat(r): return [[(r[i]>>j)&1 for j in range(9)] for i in range(9)]
def add(A,B): return [[(A[i][j]^B[i][j]) for j in range(9)] for i in range(9)]
def mul(A,B): return [[sum(A[i][k]&B[k][j] for k in range(9))&1 for j in range(9)] for i in range(9)]
def rank(A):
    a=[r[:] for r in A]; rk=0
    for c in range(9):
        p=next((r for r in range(rk,9) if a[r][c]),None)
        if p is None: continue
        a[rk],a[p]=a[p],a[rk]
        for r in range(9):
            if r!=rk and a[r][c]: a[r]=[x^y for x,y in zip(a[r],a[rk])]
        rk+=1
    return rk
def det(A): return 1 if rank(A)==9 else 0
def inv(A):
    a=[A[i][:]+[int(i==j) for j in range(9)] for i in range(9)]
    for c in range(9):
        p=next(r for r in range(c,9) if a[r][c]); a[c],a[p]=a[p],a[c]
        for r in range(9):
            if r!=c and a[r][c]: a[r]=[x^y for x,y in zip(a[r],a[c])]
    return [r[9:] for r in a]
def col(x):
    return any(all(not x[e] or c[E[e][0]]!=c[E[e][1]] for e in range(10)) for c in itertools.product(range(3),repeat=5))
def main():
    k=int(sys.argv[sys.argv.index('--corank')+1]) if '--corank' in sys.argv else 3
    Bc={}
    for l in open(sys.argv[1]):
        t=list(map(int,l.split()))
        if len(t)==10: Bc[t[0]]=rows2mat(t[1:])
    assert sorted(Bc)==list(range(10)), sorted(Bc)
    C=[[int(i==j and i>=k) for j in range(9)] for i in range(9)]
    M=C
    for e in range(10): M=add(M,Bc[e])
    assert det(M)==1, 'C + sum B not invertible'
    Mi=inv(M); B={e:mul(Mi,Bc[e]) for e in range(10)}
    I=[[int(i==j) for j in range(9)] for i in range(9)]
    bad=0
    for xs in range(1024):
        x=[(xs>>e)&1 for e in range(10)]
        A=I
        for e in range(10):
            if x[e]: A=add(A,B[e])
        if det(A)!=int(col(x)): bad+=1
    print('ranks', [rank(B[e]) for e in range(10)], 'wrong x:', bad)
    if bad: return
    # conjugation to (B 0) 0 0 = 0: v in ker B0, w with w.v = 1; P^-1 = [v | basis of ker w]
    B0=B[0]
    v=next([ (s>>j)&1 for j in range(9)] for s in range(1,512) if all(sum(B0[i][j]&((s>>j)&1) for j in range(9))%2==0 for i in range(9)))
    jv=v.index(1); Q=[[0]*9 for _ in range(9)]  # columns of P^-1
    for i in range(9): Q[i][0]=v[i]
    cols=[j for j in range(9) if j!=jv]
    for c,j in enumerate(cols,1):
        for i in range(9): Q[i][c]=int(i==j)
    P=inv(Q); Bn={e:mul(mul(P,B[e]),Q) for e in range(10)}
    print('(B 0) 0 0 =', Bn[0][0][0])
    for e in range(10): print('B', e, [''.join(map(str,r)) for r in Bn[e]])
if __name__=='__main__': main()

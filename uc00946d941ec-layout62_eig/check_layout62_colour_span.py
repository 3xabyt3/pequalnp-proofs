# per-colour exact span test of a PARAMS file's sides: bad-word tensors span S_c; clean words inside S_c are forced zero
import sys, itertools, sympy as sp, numpy as np
exec(open('chk_eig.py').read().split("H={")[0])
MAXL=int(sys.argv[2]); LN=['D','DT','K0','T0','K1','T1','K2','T2']
words=[w for L in range(MAXL+1) for w in itertools.product(range(8),repeat=L) if sum(1 for e in w if e<2)<=1]
ten={w: [int(a)*int(b) for a in run(MA,x,w) for b in run(MB,y,w[::-1])] for w in words}
for c in [int(t) for t in sys.argv[3].split(',')]:
    clean=lambda w: all((e&1) or e==2+2*c for e in w)
    bad=[ten[w] for w in words if not clean(w)]
    M=sp.Matrix(bad) if bad else sp.zeros(1,9); r=M.rank()
    inside=[w for w in words if clean(w) and sp.Matrix(bad+[ten[w]]).rank()==r]
    print('colour',c,'bad rank',r,'clean inside:',[[LN[e] for e in w] for w in inside][:12], len(inside))

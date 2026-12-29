# encoder decode output (RECHECK + B= json) + k -> stdin format for p6_lastedge_gen (A0 = diag(I_{6-k},0_k), rows as bitmasks)
import sys, json
k=int(sys.argv[2]); txt=open(sys.argv[1]).read()
assert 'RECHECK OK' in txt, 'recheck failed'
B=json.loads(txt.split('B=',1)[1].strip())
rows=lambda M:[sum(M[i][j]<<j for j in range(6)) for i in range(6)]
A0=[(1<<i) if i<6-k else 0 for i in range(6)]
print(' '.join(map(str,A0))); [print(' '.join(map(str,rows(Bm)))) for Bm in B]

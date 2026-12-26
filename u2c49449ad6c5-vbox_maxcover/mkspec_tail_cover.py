import json,sys
B=sys.argv[1]; C=sys.argv[2]; need=int(sys.argv[3]); out=sys.argv[4]
KK=3; KV=8; K=KK+KV
cl=[]
for k in range(KK,K): cl.append([f"-x:{k}:0"])
spec={"K":K,"style":"closed","nonempty":True,
 "skip":[{"rows":[0,1,5,6,13,23],"cols":"closure"},{"rows":[int(x) for x in B.split(',')],"cols":"closure"},{"rows":[int(x) for x in C.split(',')],"cols":"closure"}],
 "clauses":cl,
 "atleast":[{"lits":[f"x:{k}:*"],"k":2} for k in range(KK,K)],
 "area":{"boxes":list(range(K)),"excl":[],"incl":list(range(KK,K)),"min":need,"cells":"target"},
 "symbreak":{"mode":"lex","from":KK}}
M=[34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def cols(S):
    return [j for j in range(30) if all(not (M[i]>>j)&1 for i in S)]
a={}
for S in ([0,1,5,6,13,23],[int(x) for x in B.split(',')],[int(x) for x in C.split(',')]):
    for i in S:
        for j in cols(S): a[(i,j)]=a.get((i,j),0)+1
if '--caps' in sys.argv:
    spec["atmost"]=[]
    for (i,j),v in sorted(a.items()):
        if v>=3: spec["clauses"]+=[["-cell:%d:%d:%d"%(k,i,j)] for k in range(KK,K)]
        else: spec["atmost"].append({"lits":["cell:%d:%d:%d"%(k,i,j) for k in range(KK,K)],"k":3-v})
json.dump(spec,open(out,'w'))

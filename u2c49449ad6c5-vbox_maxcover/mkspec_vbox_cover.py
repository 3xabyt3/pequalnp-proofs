# spec: KV closed boxes (>=2 rows, row 0 excluded) cover >= need cells of D (A,B,C cells skipped); no full cover
import json,sys
B=sys.argv[1]; C=sys.argv[2]; need=int(sys.argv[3]); out=sys.argv[4]; KV=8
spec={"K":KV,"style":"closed","nonempty":True,"cover":False,
 "skip":[{"rows":[0,1,5,6,13,23],"cols":"closure"},{"rows":[int(x) for x in B.split(',')],"cols":"closure"},{"rows":[int(x) for x in C.split(',')],"cols":"closure"}],
 "clauses":[[f"-x:{k}:0"] for k in range(KV)],
 "atleast":[{"lits":[f"x:{k}:*"],"k":2} for k in range(KV)],
 "area":{"boxes":list(range(KV)),"excl":[],"incl":list(range(KV)),"min":need,"cells":"target"},
 "symbreak":{"mode":"lex","from":0}}
json.dump(spec,open(out,'w'))

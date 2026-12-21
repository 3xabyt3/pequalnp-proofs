"""gen_php.py P H OUT.cnf: pigeonhole CNF, P pigeons into H holes (UNSAT when P > H)."""
import sys
P, H, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
v = lambda p, h: p * H + h + 1
cl = [[v(p, h) for h in range(H)] for p in range(P)]
cl += [[-v(p, h), -v(q, h)] for h in range(H) for p in range(P) for q in range(p + 1, P)]
with open(out, "w") as f:
    f.write(f"p cnf {P*H} {len(cl)}\n")
    for c in cl:
        f.write(" ".join(map(str, c)) + " 0\n")

# (1) re-check that the 11 chosen 5-sets cover every admissible W; (2) min cover if the 3 closing 4-sets are allowed too
import itertools, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
others = [4, 7, 8, 12, 19, 23, 24, 28]
ok = lambda c: (4 in c or 7 in c) and not (24 in c and 28 in c)
Ws = [set(c) | {2} for r in (5, 6, 7, 8) for c in itertools.combinations(others, r) if ok(c)]
sel = [{2,4,7,8,12},{2,4,7,23,24},{2,4,7,23,28},{2,4,8,12,23},{2,4,8,19,23},{2,4,12,19,24},{2,4,12,19,28},{2,7,8,12,23},{2,7,8,19,24},{2,7,8,19,28},{2,7,12,19,23}]
print('admissible W:', len(Ws), 'uncovered by the 11:', [sorted(W) for W in Ws if not any(T <= W for T in sel)])
Ts = [set(c) | {2} for c in itertools.combinations(others, 4) if ok(c)] + [{2,4,7,8},{2,4,8,12},{2,4,19,23}]
M = np.array([[1 if T <= W else 0 for T in Ts] for W in Ws])
res = milp(c=np.ones(len(Ts)), constraints=LinearConstraint(M, lb=1), integrality=np.ones(len(Ts)), bounds=Bounds(0, 1))
print('min cover with 3 closing 4-sets allowed:', int(round(res.fun)), [sorted(Ts[i]) for i in np.where(res.x > .5)[0]])

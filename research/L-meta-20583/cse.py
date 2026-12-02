"""Common-subexpression extraction for a shared OR network.
Targets are sets of current wire ids. Each step: candidate c = intersection of two targets' representations (|c|>=2);
k = #targets whose representation contains c; net saving (k-1)*(|c|-1). Pick the best (random ties, optional noise),
build c as a chain of |c|-1 ORs, substitute. End: each target costs |rep|-1. Returns total gates."""
import json, random, sys
def run(T, seed, noise=0.0):
    rnd = random.Random(seed)
    reps = [frozenset(t) for t in T]; nw = 256; cost = 0
    while True:
        cand = {}
        n = len(reps)
        for i in range(n):
            ri = reps[i]
            if len(ri) < 2: continue
            for j in range(i+1, n):
                c = ri & reps[j]
                if len(c) >= 2 and c not in cand: cand[c] = 0
        if not cand: break
        best = None; bs = -1
        for c in cand:
            k = sum(1 for r in reps if c <= r)
            s = (k-1)*(len(c)-1) + (rnd.random()*noise if noise else rnd.random()*1e-6)
            if s > bs: bs, best = s, c
        if bs < 1: break
        cost += len(best)-1; w = nw; nw += 1
        reps = [ (r - best) | {w} if best <= r else r for r in reps]
    return cost + sum(len(r)-1 for r in reps)
if __name__ == '__main__':
    T = json.load(open('targets.json'))['targets']
    a, b, noise = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    bestv = None
    for s in range(a, b):
        v = run(T, s, noise)
        if bestv is None or v < bestv: bestv = v; print(s, v, flush=True)

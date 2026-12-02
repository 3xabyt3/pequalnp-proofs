"""Greedy shared-OR network (Boolean sums): targets are sets over 256 inputs.
Each target is kept as a list of current wire ids whose union is the target. Repeatedly pick the pair of wires
occurring together in the most targets (random tie-break), add a new OR wire, substitute. Cost = #new wires."""
import json, random, sys, itertools, collections
def run(targets, seed):
    rnd = random.Random(seed)
    reps = [set(t) for t in targets]      # wire ids
    nw = 256; gates = []
    while True:
        cnt = collections.Counter()
        for r in reps:
            if len(r) > 1:
                for p in itertools.combinations(sorted(r), 2): cnt[p] += 1
        if not cnt: break
        m = max(cnt.values())
        best = [p for p, c in cnt.items() if c == m]
        a, b = rnd.choice(best)
        gates.append((a, b)); w = nw; nw += 1
        for r in reps:
            if a in r and b in r: r.discard(a); r.discard(b); r.add(w)
    return gates
if __name__ == '__main__':
    T = json.load(open('targets.json'))['targets']
    best = None
    for s in range(int(sys.argv[1]), int(sys.argv[2])):
        g = run(T, s)
        if best is None or len(g) < best[0]: best = (len(g), s); print(s, len(g), flush=True)

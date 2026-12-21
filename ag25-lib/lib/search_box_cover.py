#!/usr/bin/env python3
# tool: cover the zero cells of the AG25 25x30 pattern (minus excluded boxes) by K closed (maximal) boxes: randomized-greedy + swap local search (ls), simulated annealing on max coverage (anneal), exact greedy-gain branch and bound (bb), or threshold-randomized greedy restarts (greedy)
# in: {ls|anneal|bb|greedy} --K 12 --seed 1 --time 60 [--excl ROWS[:COLS]]... [--min-cells N] [--avoid-col J] [--rows-key MASK]   out: progress lines, 'key .. best uncovered ..' / 'BEST k of n' / 'found .. nodes ..'; ls writes cover_<key>.json (hex cell masks) when uncovered = 0
# by: linux-harvest-C 2026-12-20 (from w5/p769d/lsk.py, w6/ag_cov.py, w6/ag_bb.py)
"""search_box_cover.py  (python3 -I; stdlib only, self-contained; table M = AG(2,5) 25x30 pattern, zero = bit clear)

Target E = all zero cells minus the union of the --excl boxes.  --excl ROWS:COLS (comma lists, e.g. 0,1,5,6,13,23:2,4,7)
is that box; ROWS alone = rows x their common zero columns; 'all:25' = every row x column 25;  --rows-key MASK adds the
box of the rows in the 25-bit MASK x their common zero columns (what lsk.py takes as its first argument).
Candidates are the closed boxes (rows(c), c) restricted to E; a closed box is a maximal all-zero rectangle.

ls      lsk.py: pool = E-restricted masks of all closed boxes with >= --min-cells (20) E cells, kept in set order; each
        restart builds K boxes by randomized greedy (best 5 of the top 4000 of the pool by new cover), then swap-improves
        each position to the pool's best marginal box until stable; prints each new best 'run n best uncovered u sizes [..]'.
anneal  ag_cov.py: pool = box cells & E (>= --min-cells (30), skipping boxes through --avoid-col), restarts of 20000 swap
        moves at temperature 3.0 * 0.9997^it (floor .05), objective = covered E cells; stops after --time seconds.
greedy  gr_*.py (w4): K rounds; each takes a random box among those whose gain >= max gain - random.choice(--slack)
        (default 0,0,0,1,1,2,3) over all closed boxes with >= --min-cells (15) E cells; --avoid-row R drops boxes
        through row R; --row-cap R=n limits boxes through R; a restart is abandoned when uncovered > (rounds left)
        * --stop-bound (54); prints 'best uncovered u [gains]' and 'done best u'.  Block order differs from the
        scratch pickle, so same-seed runs match only in distribution.
bb      ag_bb.py: exact search 'K boxes cover E'; branch only on boxes whose gain equals the current max gain (greedy
        order) and prune when max gain < ceil(left/K); prints 'found B nodes N time T'.  (complete only if the
        greedy-order restriction is what you want: it is the scratch script's argument for 'no cover with K').
"""
import sys, json, random, math, time, argparse
from collections import deque

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F = (1 << 30) - 1
ALLR = (1 << 25) - 1
Z = [(~m) & F for m in M]                                           # zero columns of row i
colrows = [sum(1 << i for i in range(25) if Z[i] >> j & 1) for j in range(30)]
pc = int.bit_count if hasattr(int, 'bit_count') else (lambda x: bin(x).count('1'))


def cl_cols(R):
    c = F
    for i in range(25):
        if R >> i & 1:
            c &= Z[i]
    return c


def parse_box(s):
    r, _, c = s.partition(':')
    rows = list(range(25)) if r == 'all' else [int(t) for t in r.split(',')]
    cols = [int(t) for t in c.split(',')] if c else [j for j in range(30) if all(Z[i] >> j & 1 for i in rows)]
    return rows, cols


def excluded(args):
    ex = [parse_box(s) for s in args.excl]
    if args.rows_key:
        T = [i for i in range(25) if args.rows_key >> i & 1]
        ex.append((T, [j for j in range(30) if all(Z[i] >> j & 1 for i in T)]))
    return ex


def closed_boxes_bfs():
    seen = set(); q = deque()
    for j in range(30):
        R = ALLR & colrows[j]; q.append((R, cl_cols(R)))
    while q:
        R, C = q.popleft()
        if (R, C) in seen or R == 0:
            continue
        seen.add((R, C))
        for j in range(30):
            if not C >> j & 1:
                R2 = R & colrows[j]
                if R2:
                    q.append((R2, cl_cols(R2)))
    return seen


def cells_mask(R, C):
    m = 0
    for i in range(25):
        if R >> i & 1:
            m |= C << (30 * i)
    return m


def target_full(ex):
    T = sum(Z[i] << (30 * i) for i in range(25))
    for rows, cols in ex:
        T &= ~cells_mask(sum(1 << i for i in rows), sum(1 << j for j in cols))
    return T


def run_ls(a):
    ex = excluded(a)
    random.seed(a.seed); KK = a.K; secs = a.time
    Er = []
    for i in range(25):
        e = Z[i]
        for rows, cols in ex:
            if i in rows:
                e &= ~sum(1 << j for j in cols)
        Er.append(e & F)
    lat = {F}
    for i in range(25):
        lat |= {c & Z[i] for c in lat}
    idx = {}
    for i in range(25):
        for j in range(30):
            if Er[i] >> j & 1:
                idx[(i, j)] = len(idx)
    N = len(idx)
    masks = set()
    for c in lat:
        if c == 0:
            continue
        m = 0
        for i in range(25):
            if Z[i] & c == c:
                x = Er[i] & c
                while x:
                    b = x & -x; j = b.bit_length() - 1; m |= 1 << idx[(i, j)]; x ^= b
        if pc(m) >= a.min_cells:
            masks.add(m)
    P = sorted(masks, key=lambda m: -pc(m))
    print('E', N, 'pool', len(P), flush=True)
    best = N; t0 = time.time(); runs = 0
    while time.time() - t0 < secs:
        runs += 1
        S = []; cov = 0
        for _ in range(KK):
            cand = sorted(P[:4000], key=lambda m: -pc(m & ~cov))[:5]
            b = random.choice(cand); S.append(b); cov |= b
        improved = True
        while improved and time.time() - t0 < secs:
            improved = False
            for k in random.sample(range(KK), KK):
                rest = 0
                for q, m in enumerate(S):
                    if q != k:
                        rest |= m
                cur = pc(rest | S[k]); bm = max(P, key=lambda m: pc(rest | m))
                if pc(rest | bm) > cur:
                    S[k] = bm; improved = True
        allc = 0
        for m in S:
            allc |= m
        unc = N - pc(allc)
        if unc < best:
            best = unc
            print('run %d best uncovered %d sizes %s' % (runs, best, sorted([pc(m) for m in S], reverse=True)), flush=True)
            if best == 0:
                json.dump([hex(m) for m in S], open('cover_%d.json' % a.rows_key, 'w'))
    print('key', a.rows_key, 'runs', runs, 'best uncovered', best)


def run_anneal(a):
    ex = excluded(a)
    seen = closed_boxes_bfs()
    T = target_full(ex)
    print('target cells', pc(T))
    cand = [cells_mask(R, C) & T for R, C in seen if not (a.avoid_col >= 0 and C >> a.avoid_col & 1)]
    cand = [c for c in cand if pc(c) >= a.min_cells]
    print('cands', len(cand))
    random.seed(a.seed)
    best = 0; t0 = time.time(); KK = a.K
    while time.time() - t0 < a.time:
        S = random.sample(range(len(cand)), KK)
        def cov(S):
            u = 0
            for k in S:
                u |= cand[k]
            return pc(u)
        cur = cov(S); Tm = 3.0
        for it in range(20000):
            k = random.randrange(KK); old = S[k]; S[k] = random.randrange(len(cand))
            nv = cov(S)
            if nv >= cur or random.random() < math.exp((nv - cur) / Tm):
                cur = nv
            else:
                S[k] = old
            Tm = max(0.05, Tm * 0.9997)
            if cur > best:
                best = cur
        print('restart best', best, 'cur', cur, flush=True)
    print('BEST', best, 'of', pc(T))


def run_bb(a):
    ex = excluded(a)
    sys.setrecursionlimit(10000)
    seen = closed_boxes_bfs()
    E = target_full(ex)
    print('E', pc(E), flush=True)
    rects = [cells_mask(R, C) for R, C in seen]
    rects = [r for r in rects if r & E]
    print('rects', len(rects), flush=True)
    st = {'nodes': 0, 'found': False}; t0 = time.time()

    def bb(left, k):
        st['nodes'] += 1
        if left == 0:
            st['found'] = True; return True
        if k == 0:
            return False
        need = -(-pc(left) // k)
        gains = [(pc(r & left), i) for i, r in enumerate(rects)]
        gmax = max(g for g, _ in gains)
        if gmax < need:
            return False
        for g, i in gains:
            if g == gmax:
                if bb(left & ~rects[i], k - 1):
                    return True
            if time.time() - t0 > a.time:
                return False
        return False
    bb(E, a.K)
    print('found', st['found'], 'nodes', st['nodes'], 'time', round(time.time() - t0))


def run_greedy(a):
    ex = excluded(a)
    E = target_full(ex)
    print('cells', pc(E), flush=True)
    avoid = [int(t) for t in a.avoid_row.split(',')] if a.avoid_row else []
    caps = {int(t.split('=')[0]): int(t.split('=')[1]) for t in a.row_cap.split(',')} if a.row_cap else {}
    slack = [int(t) for t in a.slack.split(',')]
    ms, rw = [], []
    for R, C in sorted(closed_boxes_bfs(), key=lambda b: (-pc(b[0]) * pc(b[1]), b)):
        if any(R >> r & 1 for r in avoid):
            continue
        m = cells_mask(R, C) & E
        if pc(m) >= a.min_cells:
            ms.append(m); rw.append(R)
    print('blocks', len(ms), flush=True)
    random.seed(a.seed); t0 = time.time(); best = 10 ** 9
    while time.time() - t0 < a.time:
        R = E; cnt = {r: 0 for r in caps}; seq = []
        for n in range(a.K, 0, -1):
            gs = []
            for k, m in enumerate(ms):
                if any(rw[k] >> r & 1 and cnt[r] >= c for r, c in caps.items()):
                    gs.append(-1)
                else:
                    gs.append(pc(m & R))
            mx = max(gs); thr = mx - random.choice(slack)
            k = random.choice([k for k, g in enumerate(gs) if g >= thr])
            for r in caps:
                cnt[r] += rw[k] >> r & 1
            seq.append(gs[k]); R &= ~ms[k]
            if pc(R) > (n - 1) * a.stop_bound:
                break
        left = pc(R)
        if left < best:
            best = left; print('best uncovered', best, seq, flush=True)
    print('done best', best)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('mode', choices=['ls', 'anneal', 'bb', 'greedy'])
    ap.add_argument('--K', type=int, default=12)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--time', type=float, default=60)
    ap.add_argument('--excl', action='append', default=[], help='ROWS[:COLS] box removed from the target (repeatable)')
    ap.add_argument('--rows-key', type=int, default=0, help='25-bit row mask; its closed box is also excluded (ls/lsk key)')
    ap.add_argument('--min-cells', type=int, default=None, help='min E cells of a pool box (ls 20, anneal 30)')
    ap.add_argument('--avoid-col', type=int, default=-1, help='anneal: drop boxes containing this column')
    ap.add_argument('--avoid-row', default='', help='greedy: drop boxes through these rows (comma list)')
    ap.add_argument('--row-cap', default='', help='greedy: R=n,.. at most n chosen boxes through row R')
    ap.add_argument('--slack', default='0,0,0,1,1,2,3', help='greedy: gain slack drawn at random each round')
    ap.add_argument('--stop-bound', type=int, default=54, help='greedy: max cells one box can add (abandon restart if hopeless)')
    a = ap.parse_args()
    if a.min_cells is None:
        a.min_cells = {'ls': 20, 'anneal': 30, 'greedy': 15}.get(a.mode, 30)
    {'ls': run_ls, 'anneal': run_anneal, 'bb': run_bb, 'greedy': run_greedy}[a.mode](a)


if __name__ == '__main__':
    main()

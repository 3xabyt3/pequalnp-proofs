#!/usr/bin/env python3
# tool: find a small subset F of the target cells of an AG25 rectangle-cover instance whose exact cover number by zero rectangles (closed blocks over the allowed columns) exceeds K, i.e. a small integer hard core proving 'no K-cover' (counterexample-guided: exact DFS cover of F with <= K traces; if found, extend the traces to full blocks and add the uncovered target cell with fewest blocks; stop when the DFS proves no K-cover of F)
# in: --max-cols 12 --avoid-cols 23 --excl R:C (repeatable, rows,..:cols,.. rectangle; C may be 'cols' = common zero cols of R) --excl-f S (repeatable, remove f(S) = rows zero on S x S) --k 11 --time 600 --seed 0 --dfs-nodes N --batch 1 --ls-passes 1 --out F.json   out: per round 'round n |F| cover-found/none nodes'; final 'CORE |F|=n cover number > K' + F.json {cells, k, nodes}; exit 0 core found, 2 timeout
# by: w5 2026-12-20 (from 9c102af326f8); w6 2026-12-21 --max-cols (04ccf931cebf)
"""search_hard_core_subset.py (python3 -I; stdlib only; self-contained)

Pattern: z i j <-> ((i + j//5*(5 - i//5)) if j < 25 else i//5) % 5 != j % 5 (AG(2,5) point/line non-incidence).
Target T = zero cells in allowed columns minus the excluded rectangles and f(S) parts.
Blocks = closed zero rectangles of the table restricted to the allowed columns (every zero rectangle with
columns in the allowed set lies in one), as bitmasks over T.
The final F is a certificate: every family of K zero rectangles (allowed columns) misses a cell of F.
Check it independently with --verify F.json (exact DFS only, no growth).
"""
import argparse, json, random, sys, time


def zf(i, j):
    return ((i + j // 5 * (5 - i // 5)) if j < 25 else i // 5) % 5 != j % 5


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--avoid-cols', default='')
    ap.add_argument('--avoid-rows', default='', help='drop closed blocks containing any of these rows (w6 b9688742c59d: good boxes avoid row 2)')
    ap.add_argument('--max-cols', type=int, default=30, help='keep only closed blocks with at most this many columns')
    ap.add_argument('--excl', action='append', default=[])
    ap.add_argument('--excl-f', action='append', default=[])
    ap.add_argument('--k', type=int, default=11)
    ap.add_argument('--time', type=float, default=600)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--dfs-nodes', type=int, default=5_000_000)
    ap.add_argument('--start', default='', help='start cells i,j;i,j')
    ap.add_argument('--verify', default='')
    ap.add_argument('--out', default='')
    ap.add_argument('--batch', type=int, default=1, help='uncovered cells added per round (distinct rows/cols)')
    ap.add_argument('--ls-passes', type=int, default=1, help='local-search passes extending the F-cover to T')
    a = ap.parse_args()
    t0 = time.time()
    rnd = random.Random(a.seed)
    Z = [[zf(i, j) for j in range(30)] for i in range(25)]
    avoid = {int(x) for x in a.avoid_cols.split(',') if x}
    C = [c for c in range(30) if c not in avoid]

    def rows_of(S):
        return {i for i in range(25) if all(Z[i][j] for j in S)}

    excl = set()
    for e in a.excl:
        R, Cs = e.split(':')
        R = {int(x) for x in R.split(',')}
        Cs = {j for j in range(30) if all(Z[i][j] for i in R)} if Cs == 'cols' else {int(x) for x in Cs.split(',')}
        excl |= {(i, j) for i in R for j in Cs}
    for s in a.excl_f:
        S = {int(x) for x in s.split(',')}
        excl |= {(i, j) for i in rows_of(S) for j in S}
    tgt = [(i, j) for i in range(25) for j in C if Z[i][j] and (i, j) not in excl]
    tix = {x: k for k, x in enumerate(tgt)}
    m = len(tgt)
    Tall = (1 << m) - 1
    rowm = [0] * 25
    colm = {c: 0 for c in C}
    for k, (i, j) in enumerate(tgt):
        rowm[i] |= 1 << k
        colm[j] |= 1 << k
    # closed blocks over allowed columns
    cz = {c: sum(1 << i for i in range(25) if Z[i][c]) for c in C}
    full = (1 << 25) - 1
    seen = {full}
    fr = [full]
    while fr:
        nf = []
        for R in fr:
            for c in C:
                R2 = R & cz[c]
                if R2 and R2 not in seen:
                    seen.add(R2)
                    nf.append(R2)
        fr = nf
    blocks = set()
    for R in seen:
        Cs = [c for c in C if cz[c] & R == R]
        if not Cs or len(Cs) > a.max_cols or any(R >> int(x) & 1 for x in a.avoid_rows.split(',') if x):
            continue
        rs = 0
        for i in range(25):
            if R >> i & 1:
                rs |= rowm[i]
        cs = 0
        for c in Cs:
            cs |= colm[c]
        b = rs & cs
        if b:
            blocks.add(b)
    blocks = list(blocks)
    deg = [0] * m
    for b in blocks:
        x = b
        while x:
            l = x & -x
            deg[l.bit_length() - 1] += 1
            x ^= l
    print(f'target {m} cells, {len(blocks)} distinct block traces on T, {time.time()-t0:.1f}s', flush=True)

    def bits(x):
        out = []
        while x:
            l = x & -x
            out.append(l.bit_length() - 1)
            x ^= l
        return out

    def cover_dfs(F, K, node_cap, tr=None):
        """exact: is there a cover of F by <= K traces? returns (list of traces | None, nodes, complete)"""
        if tr is None:
            tr = {b & F for b in blocks}
        tr = set(tr)
        tr.discard(0)
        mx = list(tr)  # dominated traces are pruned at each branching
        fc = bits(F)
        bycell = {c: [t for t in mx if t >> c & 1] for c in fc}
        nby = {c: len(bycell[c]) for c in fc}
        compat = {c: 0 for c in fc}
        for c in fc:
            for t in bycell[c]:
                compat[c] |= t
        nodes = [0]
        memo = {}
        mxs = max(bin(t).count('1') for t in mx)

        def lb(U):
            cells = sorted(bits(U), key=lambda c: bin(compat[c] & U).count('1'))
            blk = 0
            n = 0
            for c in cells:
                if not (blk >> c & 1):
                    n += 1
                    blk |= compat[c]
            return n

        def rec(U, budget):
            nodes[0] += 1
            if nodes[0] > node_cap:
                raise TimeoutError
            if U == 0:
                return []
            if budget == 0:
                return None
            if memo.get(U, -1) >= budget:
                return None
            if bin(U).count('1') > budget * mxs or lb(U) > budget:
                memo[U] = budget
                return None
            c = min(bits(U), key=lambda c: nby[c])
            opts = sorted({t & U for t in bycell[c]}, key=lambda t: -bin(t).count('1'))
            keep = []
            for o in opts:
                if not any(o & k == o for k in keep):
                    keep.append(o)
            for o in keep:
                r = rec(U & ~o, budget - 1)
                if r is not None:
                    return [o] + r
            memo[U] = budget
            return None

        try:
            r = rec(F, K)
            return r, nodes[0], True, len(mx)
        except TimeoutError:
            return None, nodes[0], False, len(mx)

    if a.verify:
        d = json.load(open(a.verify))
        F = 0
        for i, j in d['cells']:
            F |= 1 << tix[(i, j)]
        r, nd, ok, nmx = cover_dfs(F, a.k, 10 ** 12)
        print('VERIFY', 'cover found' if r is not None else f'no {a.k}-cover of F (|F|={len(d["cells"])}, {nmx} maximal traces, {nd} nodes)')
        sys.exit(0 if r is None else 1)

    F = 0
    if a.start:
        for p in a.start.split(';'):
            i, j = map(int, p.split(','))
            F |= 1 << tix[(i, j)]
    else:
        F = 1 << min(range(m), key=lambda k: deg[k])
    cur = [b & F for b in blocks]

    def add_cell(k):
        bk = 1 << k
        for q, b in enumerate(blocks):
            if b & bk:
                cur[q] |= bk

    rnd_round = 0
    while time.time() - t0 < a.time:
        rnd_round += 1
        r, nd, ok, nmx = cover_dfs(F, a.k, a.dfs_nodes, set(cur))
        nF = bin(F).count('1')
        if not ok:
            print(f'round {rnd_round} |F|={nF} DFS node cap hit ({nd} nodes, {nmx} traces)', flush=True)
            break
        if r is None:
            cells = [tgt[k] for k in bits(F)]
            print(f'CORE |F|={nF} cover number > {a.k} ({nd} nodes, {nmx} maximal traces, {time.time()-t0:.0f}s)', flush=True)
            print('F', ';'.join(f'{i},{j}' for i, j in cells))
            if a.out:
                json.dump({'cells': cells, 'k': a.k, 'nodes': nd, 'target': len(tgt), 'avoid': sorted(avoid)}, open(a.out, 'w'))
            sys.exit(0)
        # extend traces to full blocks greedily (max new target coverage), add an uncovered cell
        sol = []
        cov = 0
        for t in sorted(r, key=lambda t: -bin(t).count('1')):
            b = max((b for b in blocks if b & t == t), key=lambda b: (bin(b & ~cov).count('1'), rnd.random()))
            sol.append(b)
            cov |= b
        for _ in range(a.ls_passes):  # keep F covered, maximise T coverage
            for q in range(len(sol)):
                oth = 0
                for p2, b2 in enumerate(sol):
                    if p2 != q:
                        oth |= b2
                priv = F & ~oth
                sol[q] = max((b for b in blocks if b & priv == priv), key=lambda b: (bin(b & ~oth).count('1'), rnd.random()))
        cov = 0
        for b in sol:
            cov |= b
        unc = Tall & ~cov
        uc = bits(unc)
        if not uc:
            print(f'round {rnd_round}: a full {a.k}-cover of T exists (cover found)', flush=True)
            sys.exit(1)
        picks = []
        usedr, usedc = set(), set()
        for k in sorted(uc, key=lambda k: (deg[k], rnd.random())):
            i, j = tgt[k]
            if i in usedr or j in usedc:
                continue
            picks.append(k); usedr.add(i); usedc.add(j)
            if len(picks) >= a.batch:
                break
        for k in picks:
            F |= 1 << k
            add_cell(k)
        print(f'round {rnd_round} |F|={nF} cover with {len(r)} ({nd} nodes) uncovered {len(uc)} -> add {[tgt[k] for k in picks]} {time.time()-t0:.0f}s', flush=True)
    print('TIMEOUT', flush=True)
    sys.exit(2)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
# tool: branch census for 'no K closed zero rectangles cover the target' on the AG25 table: branch on the block covering one cell; each option's residual count-LP dual y (scaled so every block load <= 1, zero on fixed+option cells) also bounds every other option B' by |fixed| + 1 + sum(y) - y(B') (weak duality), so one LP closes many options; sharded, resumable, shards share closures through state files
# in: SPEC.json SHARD NSHARDS SECONDS  (spec: target [[i,j]..], drop_rows [..], avoid_cols [..], fixed [[rows]..], forbid [[rows]..], K, cell [i,j] or null = rarest, state_prefix)   out: per pivot 'pivot b LP x own bound y newly closed n ...'; final 'DONE' / 'INCOMPLETE shard ..' + PREFIX_k_N.json {closed: block -> [pivot, bound], lps} + .left
# by: w5 2026-12-20 (from 6a8aa1d77806; lemma + first version by Fable for 9c102af326f8, w5/p9c10/fable/transfer6.py)
import sys, os, time, json, random, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp
from solve_colgen_lp import solve   # copy tools/lib/lp/solve_colgen_lp.py next to this file


def zf(i, j):
    return ((i + j // 5 * (5 - i // 5)) if j < 25 else i // 5) % 5 != j % 5


def main():
    spec = json.load(open(sys.argv[1])); sh = int(sys.argv[2]); nsh = int(sys.argv[3]); budget = float(sys.argv[4])
    pre = spec.get('state_prefix', 'dtb'); state = '%s_%d_%d.json' % (pre, sh, nsh)
    t00 = time.time(); EPS = 1e-6; K = spec['K']
    Z = [[zf(i, j) for j in range(30)] for i in range(25)]
    rowsok = [i for i in range(25) if i not in set(spec.get('drop_rows', []))]
    C = [c for c in range(30) if c not in set(spec.get('avoid_cols', []))]
    cz = {c: sum(1 << i for i in rowsok if Z[i][c]) for c in C}
    full = sum(1 << i for i in rowsok); seen = {full}; fr = [full]
    while fr:
        nf = []
        for R in fr:
            for c in C:
                R2 = R & cz[c]
                if R2 and R2 not in seen:
                    seen.add(R2); nf.append(R2)
        fr = nf
    forbid = {sum(1 << i for i in r) for r in spec.get('forbid', [])}
    fixed = {sum(1 << i for i in r) for r in spec.get('fixed', [])}
    tgt = sorted(tuple(x) for x in spec['target']); tix = {x: k for k, x in enumerate(tgt)}
    ri = []; ci = []; nb = 0; masks = []; fixcells = set()
    for R in sorted(seen):
        S = [c for c in C if cz[c] & R == R]
        if not S or R in forbid:
            continue
        rl = [i for i in range(25) if R >> i & 1]
        ks = [tix[(i, c)] for i in rl for c in S if (i, c) in tix]
        if R in fixed:
            fixcells |= set(ks); continue
        b = nb; nb += 1; masks.append(R)
        ri += ks; ci += [b] * len(ks)
    n = nb; m = len(tgt)
    A = sp.csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(m, n)); AT = A.T.tocsr()
    free = np.ones(m, bool); free[list(fixcells)] = False
    if spec.get('cell'):
        cell = tix[tuple(spec['cell'])]
    else:
        deg = np.asarray(A.sum(axis=1)).ravel(); deg[~free] = 1e18; cell = int(np.argmin(deg))
    opts = [int(x) for x in sp.csr_matrix(A)[cell].indices]; O = AT[opts]
    budgetK = K - len(fixed) - 1        # boxes left after fixed + option
    mine = [k for k in range(len(opts)) if k % nsh == sh]
    st = json.load(open(state)) if os.path.exists(state) else {'closed': {}, 'lps': []}
    closed = {int(k): v for k, v in st['closed'].items()}
    print('target', m, 'fixed-covered', int((~free).sum()), 'blocks', n, 'cell', tgt[cell], 'options', len(opts), 'shard', len(mine), flush=True)
    rng = random.Random(sh); order = mine[:]; rng.shuffle(order); warm = None
    for k in order:
        if time.time() - t00 > budget:
            break
        for f in glob.glob('%s_*_%d.json' % (pre, nsh)):
            if f != state:
                try:
                    closed.update({int(a): v for a, v in json.load(open(f))['closed'].items() if int(a) not in closed})
                except Exception:
                    pass
        if opts[k] in closed:
            continue
        b = int(opts[k]); t0 = time.time()
        inB = (np.asarray(AT[b].todense()).ravel() > 0) | ~free
        bub = np.where(inB, 0.0, -1.0)
        obj, art, idx, r = solve(np.ones(n), -A, bub, sp.csr_matrix((0, n)), np.zeros(0), init_idx=warm)
        if obj is None:
            print('pivot', b, 'no convergence'); continue
        warm = idx
        y = -r.ineqlin.marginals; y[inB] = 0; y[y < 0] = 0
        y = y / max(1.0, (AT @ y).max())
        bound = len(fixed) + 1 + y.sum() - (O @ y)
        new = 0
        for kk in range(len(opts)):
            if opts[kk] not in closed and bound[kk] > K + EPS:
                closed[opts[kk]] = [b, float(bound[kk])]; new += 1
        own = float(bound[k])
        st['lps'].append([b, float(obj), own, new]); st['closed'] = {str(a): v for a, v in closed.items()}
        json.dump(st, open(state + '.tmp', 'w')); os.replace(state + '.tmp', state)
        left = sum(1 for kk in mine if opts[kk] not in closed)
        print('pivot', b, 'LP %.4f' % (obj + len(fixed) + 1), 'own bound %.4f' % own, 'OWN OPEN (LOW option!)' if own <= K + EPS else '',
              'newly closed', new, '| shard left', left, '%.0fs' % (time.time() - t0), flush=True)
    left = [opts[kk] for kk in mine if opts[kk] not in closed]
    json.dump(left, open(state + '.left', 'w'))
    print('DONE' if not left else 'INCOMPLETE', 'shard', sh, '/', nsh, 'LPs', len(st['lps']), 'closed', len(mine) - len(left), 'left', len(left), '%.0fs' % (time.time() - t00), flush=True)


if __name__ == '__main__':
    main()

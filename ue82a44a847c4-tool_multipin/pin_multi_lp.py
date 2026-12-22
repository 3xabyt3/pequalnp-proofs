#!/usr/bin/env python3
# tool: AG25 cover LP with fixed closed boxes + K free closed boxes, one or more cells pinned to an EXACT free multiplicity (Σ_{b∋cell} x_b = k), all-cell cap Σ_{b∋cell} x_b <= cap, row/col degree >= deg (fixed boxes count), area filter; min Σx by column generation, per pinned cell (loop) with JSON out + dual
# in: [--deficit-max D] [--no-pin] --fixed-rows '0,1,5,6,13,23;0,3,5' (closed boxes from row sets) --pin 'i,j,k' | --pin-cells 'rows=0-5' --pin-k 4 --cap 4 --deg 3 --areas 'le50,54' --blocks tools/ag25/data/blocks.bin --out res.json --shard S/N [--lp-method highs-ipm|highs|highs-ds]   out: one line per pinned cell 'cell i j obj <v> art <a>' + JSON {cell: obj, art, support}
# by: w2 2026-12-20 (5acc4544f3d0, AREA54 triple {0,3,5} m=4 piece)
"""python3 -I solve_pinned_cell_cover_lp.py --fixed-rows '0,1,5,6,13,23;0,3,5' --pin-cells rows=0-5 --pin-k 4 --cap 4 --deg 3 \
      --areas le50,54 --out res.json [--shard 0/6]

Model (LP relaxation of: the K free boxes u, together with the fixed boxes, cover every zero; cell c* is in exactly
k free boxes; every cell in at most `cap` free boxes; every row / column in >= deg boxes of fixed + free):
  min Σ_b x_b  s.t.  Σ_{b∋c} x_b >= 1 (zeros not in a fixed box),  Σ_{b∋c} x_b <= cap (all zeros),
  Σ_{b∋c*} x_b = k,  Σ_{b∋row r} x_b >= deg - #fixed∋r,  same for columns,  x >= 0,
over the maximal zero rectangles (closed boxes) whose area passes --areas.  obj > K certifies the pinned case false
(dual in JSON: y_cover, y_cap, y_pin, y_row, y_col)."""
import sys, os, json, time, struct, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]
bits = lambda x: [i for i in range(x.bit_length()) if x >> i & 1]


def closed_from_rows(rs):
    L = F30
    for i in rs:
        L &= ZROW[i]
    P = F25
    for j in bits(L):
        P &= ZCOL[j]
    return P, L


def load_blocks(fn):
    raw = open(fn, 'rb').read(); n = struct.unpack_from('<I', raw)[0]
    v = struct.unpack_from('<%dI' % (2 * n), raw, 4)
    return [(v[2 * k], v[2 * k + 1]) for k in range(n)]


def area_ok(a, spec):
    for t in spec.split(','):
        if t.startswith('le') and a <= int(t[2:]): return True
        if t.startswith('ge') and a >= int(t[2:]): return True
        if t.isdigit() and a == int(t): return True
    return False


def colgen(c, Aub, bub, Aeq, beq, init_idx, BIG=1000.0, tol=1e-9, maxit=300, log=None, method='highs-ipm'):
    Aub = sp.csc_matrix(Aub); Aeq = sp.csc_matrix(Aeq); nv = Aub.shape[1]; mu, me = Aub.shape[0], Aeq.shape[0]
    act = np.zeros(nv, bool); act[init_idx] = True
    Sub = -sp.identity(mu, format='csc')
    for it in range(maxit):
        idx = np.flatnonzero(act)
        A1 = sp.hstack([Aub[:, idx], Sub, sp.csc_matrix((mu, 2 * me))], format='csc')
        E1 = sp.hstack([Aeq[:, idx], sp.csc_matrix((me, mu)), sp.identity(me, format='csc'),
                        -sp.identity(me, format='csc')], format='csc')
        cc = np.concatenate([c[idx], np.full(mu + 2 * me, BIG)])
        if me:
            r = linprog(cc, A_ub=A1, b_ub=bub, A_eq=E1, b_eq=beq, bounds=(0, None), method=method)
        else:
            r = linprog(cc, A_ub=A1, b_ub=bub, bounds=(0, None), method=method)
        lam = r.ineqlin.marginals
        red = c - (Aub.T @ lam)
        if me:
            red = red - (Aeq.T @ r.eqlin.marginals)
        red[act] = 0
        neg = np.flatnonzero(red < -tol)
        art = r.x[len(idx):].sum()
        if log: log(f'  it {it} cols {len(idx)} obj {r.fun:.6f} art {art:.3g} negrc {len(neg)}')
        if len(neg) == 0:
            return r.fun, art, idx, r
        k = neg[np.argsort(red[neg])[:max(1500, len(idx) // 4)]]
        act[k] = True
    return None, None, idx, r


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--fixed-rows', default='')
    ap.add_argument('--pin', action='append', default=[], help='i,j,k')
    ap.add_argument('--pin-cells', default='', help='rows=A-B : every zero cell in those rows')
    ap.add_argument('--pin-k', type=int, default=4)
    ap.add_argument('--cap', type=int, default=0, help='0 = no cap rows')
    ap.add_argument('--deg', type=int, default=3)
    ap.add_argument('--areas', default='le54')
    ap.add_argument('--deficit-max', type=float, default=-1, help='add Σ x_b (54 - area_b) <= D (area deficit budget); -1 = off')
    ap.add_argument('--no-pin', action='store_true', help='root LP: no pinned cell')
    ap.add_argument('--pin-file', default='', help='lines i,j,k (w5 ue82a)')
    ap.add_argument('--avoid-ge', type=int, default=0, help='with --pin-ge: >= N boxes (fixed + free) avoid row i and col j (w5 ue82a)')
    ap.add_argument('--cross-le', type=int, default=-1, help='with --pin-ge: <= N boxes (fixed + free) meet row i or col j but miss cell (i,j) (w5 ue82a)')
    ap.add_argument('--pin-ge', action='store_true', help='pin as >= k instead of = k (w5 ue82a)')
    ap.add_argument('--blocks', default='blocks.bin')
    ap.add_argument('--extra-pins', default='', help='fable: i,j,k;i,j,k simultaneous free multiplicity >= k rows')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--out', default='')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method: highs-ipm (default since 2026-12-21, IPX + crossover = basic x and exact duals), highs (old default), highs-ds')
    a = ap.parse_args()
    fixed = [closed_from_rows([int(x) for x in s.split(',')]) for s in a.fixed_rows.split(';') if s.strip()]
    zeros = [(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1]
    cid = {c: t for t, c in enumerate(zeros)}
    fcov = set()
    for P, L in fixed:
        fcov |= {(i, j) for i in bits(P) for j in bits(L)}
    resid = [cid[c] for c in zeros if c not in fcov]
    bl = [b for b in load_blocks(a.blocks) if area_ok(bin(b[0]).count('1') * bin(b[1]).count('1'), a.areas)]
    t0 = time.time()
    ri, ci = [], []
    rowi, rowj, coli, colj = [], [], [], []
    for k, (P, L) in enumerate(bl):
        ps, ls = bits(P), bits(L)
        for i in ps:
            for j in ls:
                ri.append(cid[(i, j)]); ci.append(k)
            rowi.append(i); rowj.append(k)
        for j in ls:
            coli.append(j); colj.append(k)
    N = len(bl)
    INC = sp.csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(600, N))
    ROW = sp.csr_matrix((np.ones(len(rowi)), (rowi, rowj)), shape=(25, N))
    COL = sp.csr_matrix((np.ones(len(coli)), (coli, colj)), shape=(30, N))
    print(f'blocks {N} residual {len(resid)} build {time.time() - t0:.0f}s', flush=True)
    rneed = [a.deg - sum(1 for P, L in fixed if P >> r & 1) for r in range(25)]
    cneed = [a.deg - sum(1 for P, L in fixed if L >> r & 1) for r in range(30)]
    rr = [r for r in range(25) if rneed[r] > 0]; cc_ = [r for r in range(30) if cneed[r] > 0]
    blocks_ub = [-INC[resid]]; b_ub = [-np.ones(len(resid))]
    if a.cap:
        blocks_ub.append(INC); b_ub.append(np.full(600, float(a.cap)))
    blocks_ub += [-ROW[rr], -COL[cc_]]; b_ub += [-np.array([rneed[r] for r in rr], float), -np.array([cneed[r] for r in cc_], float)]
    if a.deficit_max >= 0:
        dfc = np.array([54 - bin(P).count('1') * bin(L).count('1') for P, L in bl], float)
        blocks_ub.append(sp.csr_matrix(dfc.reshape(1, -1))); b_ub.append(np.array([a.deficit_max]))
    for p in a.extra_pins.split(';'):
        if p.strip():
            ei, ej, ek = [int(x) for x in p.split(',')]
            blocks_ub.append(-INC[[cid[(ei, ej)]]]); b_ub.append(np.array([-float(ek)]))
    Aub = sp.vstack(blocks_ub, format='csr'); bub = np.concatenate(b_ub)
    c = np.ones(N)
    pins = [tuple(int(x) for x in p.split(',')) for p in a.pin]
    if a.pin_cells:
        lo, hi = [int(x) for x in a.pin_cells.split('=')[1].split('-')]
        pins += [(i, j, a.pin_k) for (i, j) in zeros if lo <= i <= hi]
    if a.pin_file:
        pins += [tuple(int(x) for x in l.split(',')) for l in open(a.pin_file) if l.strip()]
    if a.no_pin:
        pins = [(0, 0, -1)]
    s, ns = [int(x) for x in a.shard.split('/')]
    pins = pins[s::ns]
    res = {}
    if a.out and os.path.exists(a.out):
        res = json.load(open(a.out))
    rng = np.random.default_rng(1)
    warm = rng.choice(N, 3000, replace=False)
    for (i, j, k) in pins:
        key = f'{i},{j},{k}'
        if key in res: continue
        t1 = time.time()
        if k < 0:
            Aeq = sp.csr_matrix((0, N)); beq = np.zeros(0); init = warm
        else:
            Aeq = INC[[cid[(i, j)]]]; beq = np.array([float(k)])
            if a.pin_ge:
                Aub0, bub0 = Aub, bub
                Aub = sp.vstack([Aub0, -INC[[cid[(i, j)]]]], format='csr'); bub = np.concatenate([bub0, [-float(k)]])
                if a.avoid_ge:
                    av = np.array([0.0 if (P >> i & 1) or (L >> j & 1) else -1.0 for P, L in bl])
                    need = a.avoid_ge - sum(1 for P, L in fixed if not (P >> i & 1) and not (L >> j & 1))
                    Aub = sp.vstack([Aub, sp.csr_matrix(av.reshape(1, -1))], format='csr'); bub = np.concatenate([bub, [-float(need)]])
                if a.cross_le >= 0:
                    cr = np.array([1.0 if ((P >> i & 1) or (L >> j & 1)) and not ((P >> i & 1) and (L >> j & 1)) else 0.0 for P, L in bl])
                    fc = sum(1 for P, L in fixed if ((P >> i & 1) or (L >> j & 1)) and not ((P >> i & 1) and (L >> j & 1)))
                    Aub = sp.vstack([Aub, sp.csr_matrix(cr.reshape(1, -1))], format='csr'); bub = np.concatenate([bub, [float(a.cross_le - fc)]])
                Aeq = sp.csr_matrix((0, N)); beq = np.zeros(0)
            # warm start: random + blocks through the pinned cell
            through = INC[cid[(i, j)]].indices
            init = np.unique(np.concatenate([warm, rng.choice(through, min(2000, len(through)), replace=False)]))
        obj, art, idx, r = colgen(c, Aub, bub, Aeq, beq, init, log=print if a.verbose else None, method=a.lp_method)
        sup = [[int(bl[idx[t]][0]), int(bl[idx[t]][1]), float(r.x[t])] for t in range(len(idx)) if r.x[t] > 1e-7]
        if k >= 0 and a.pin_ge: Aub, bub = Aub0, bub0
        res[key] = dict(obj=obj, art=art, support=sup)
        print(f'cell {i} {j} k {k} obj {obj:.5f} art {art:.3g} {time.time() - t1:.0f}s', flush=True)
        if a.out:
            json.dump(res, open(a.out + '.tmp', 'w')); os.replace(a.out + '.tmp', a.out)


if __name__ == '__main__':
    main()

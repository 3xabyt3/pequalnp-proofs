#!/usr/bin/env python3
# tool: AG25 residual cover LP (fixed closed boxes + free closed boxes, min Σx, column generation) with extra linear side rows on box features: Σ|rows|·x >= / <= S, Σ|cols|·x bounds, and a pin set 'at least one free box with row i, col j, |rows| in [lo,hi]' (or exactly one option box per --option-file line); per-option census mode
# in: --fixed-rows 'R;R' [--count 'lo,hi,eq|ge|le,n']... [--rowsum-min S] [--rowsum-max S] [--colsum-min S] [--pin 'i,j,lo,hi'] [--options [--transfer]] [--box ROWS]... [--deg 3] [--K 12] [--shard S/N] [--out res.json] [--rc-out keep.txt] [--blocks bin] [--lp-method highs-ipm|highs|highs-ds]   out: root 'obj <v>' or one line per pin option 'opt <rows> <cols> obj <v>' + JSON
# by: w2 2026-12-21 (6e34344e1f62, cover_exclusion B={6,9,12} tall-box row-sum piece)
# (--transfer: dual transfer between options; measured on 019fa76dda7e it closes ~nothing: base 11.3 + 1 - load < 12)
"""Model: min Σ_b x_b over closed boxes b (360,905 maximal zero rectangles of the AG25 table)
  cover: every zero cell outside the fixed boxes in >= 1 free box;  row/col degree >= deg counting fixed boxes;
  [Σ_b |R_b| x_b >= rowsum-min]  [Σ_b |R_b| x_b <= rowsum-max]  [Σ_b |C_b| x_b >= colsum-min];
  --pin i,j,lo,hi: root mode adds Σ_{b ∈ P} x_b >= 1, P = boxes with row i, column j, lo <= |R_b| <= hi;
  --options: census mode, one LP per box in P with x_P >= 1 (box fixed as a free slot).  obj > K refutes."""
import sys, os, json, time, struct, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
bits = lambda x: [i for i in range(x.bit_length()) if x >> i & 1]
pc = lambda x: bin(x).count('1')


def closed_from_rows(rs):
    L = F30
    for i in rs: L &= ZROW[i]
    P = 0
    for i in range(25):
        if ZROW[i] & L == L: P |= 1 << i
    return P, L


def load_blocks(fn):
    raw = open(fn, 'rb').read(); n = struct.unpack_from('<I', raw)[0]
    v = struct.unpack_from('<%dI' % (2 * n), raw, 4)
    return [(v[2 * k], v[2 * k + 1]) for k in range(n)]


def colgen(c, Aub, bub, init_idx, BIG=1000.0, tol=1e-9, maxit=300, log=None, method='highs-ipm'):
    Aub = sp.csc_matrix(Aub); nv = Aub.shape[1]; mu = Aub.shape[0]
    act = np.zeros(nv, bool); act[init_idx] = True
    Sub = -sp.identity(mu, format='csc')
    for it in range(maxit):
        idx = np.flatnonzero(act)
        A1 = sp.hstack([Aub[:, idx], Sub], format='csc')
        cc = np.concatenate([c[idx], np.full(mu, BIG)])
        r = linprog(cc, A_ub=A1, b_ub=bub, bounds=(0, None), method=method)
        lam = r.ineqlin.marginals
        red = c - (Aub.T @ lam); red[act] = 0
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
    ap.add_argument('--rowsum-min', type=float); ap.add_argument('--rowsum-max', type=float)
    ap.add_argument('--colsum-min', type=float)
    ap.add_argument('--pin', default='', help='i,j,lo,hi')
    ap.add_argument('--count', action='append', default=[], help="'lo,hi,op,n': Σ x over boxes with lo<=|rows|<=hi  op(eq|ge|le) n; repeatable")
    ap.add_argument('--options', action='store_true', help='census: one LP per pin option box')
    ap.add_argument('--transfer', action='store_true', help='census: after each option LP, its dual bounds every open option B2 by (v - mu) + max(0, 1 - load(B2)) (weak duality); options with bound > K + 1e-4 are closed without an LP (recorded as {"by": pivot, "bound": b})')
    ap.add_argument('--box', action='append', default=[], help='rows of a closed box forced as a free slot (x_b >= 1); repeatable')
    ap.add_argument('--deg', type=int, default=3); ap.add_argument('--K', type=float, default=12)
    ap.add_argument('--blocks', default=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'data', 'blocks.bin'))
    ap.add_argument('--shard', default='0/1'); ap.add_argument('--out', default='')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method: highs-ipm (default since 2026-12-21, IPX + crossover = basic x and exact duals), highs (old default), highs-ds')
    ap.add_argument('--rc-out', default='', help='root mode: write blocks with reduced cost <= K - obj (+1e-6) as "rows cols rc" lines (reduced-cost fixing: the others are 0 in every integer solution with Σx <= K)')
    a = ap.parse_args()
    fixed = [closed_from_rows([int(x) for x in s.split(',')]) for s in a.fixed_rows.split(';') if s.strip()]
    for P, L in fixed: print('fixed', bits(P), bits(L))
    zeros = [(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1]
    cid = {c: t for t, c in enumerate(zeros)}
    fcov = set()
    for P, L in fixed: fcov |= {(i, j) for i in bits(P) for j in bits(L)}
    resid = [cid[c] for c in zeros if c not in fcov]
    bl = load_blocks(a.blocks); N = len(bl)
    t0 = time.time(); ri, ci, rowi, rowj, coli, colj = [], [], [], [], [], []
    for k, (P, L) in enumerate(bl):
        ps, ls = bits(P), bits(L)
        for i in ps:
            for j in ls: ri.append(cid[(i, j)]); ci.append(k)
            rowi.append(i); rowj.append(k)
        for j in ls: coli.append(j); colj.append(k)
    INC = sp.csr_matrix((np.ones(len(ri)), (ri, ci)), shape=(600, N))
    ROW = sp.csr_matrix((np.ones(len(rowi)), (rowi, rowj)), shape=(25, N))
    COL = sp.csr_matrix((np.ones(len(coli)), (coli, colj)), shape=(30, N))
    nr = np.array([pc(P) for P, L in bl], float); nc = np.array([pc(L) for P, L in bl], float)
    print(f'blocks {N} residual {len(resid)} build {time.time() - t0:.0f}s', flush=True)
    rneed = [a.deg - sum(1 for P, L in fixed if P >> r & 1) for r in range(25)]
    cneed = [a.deg - sum(1 for P, L in fixed if L >> r & 1) for r in range(30)]
    rr = [r for r in range(25) if rneed[r] > 0]; cc_ = [r for r in range(30) if cneed[r] > 0]
    U = [-INC[resid], -ROW[rr], -COL[cc_]]
    bu = [-np.ones(len(resid)), -np.array([rneed[r] for r in rr], float), -np.array([cneed[r] for r in cc_], float)]
    if a.rowsum_min is not None: U.append(sp.csr_matrix(-nr.reshape(1, -1))); bu.append(np.array([-a.rowsum_min]))
    if a.rowsum_max is not None: U.append(sp.csr_matrix(nr.reshape(1, -1))); bu.append(np.array([a.rowsum_max]))
    if a.colsum_min is not None: U.append(sp.csr_matrix(-nc.reshape(1, -1))); bu.append(np.array([-a.colsum_min]))
    for spec in a.count:
        lo, hi, op, n = spec.split(','); lo, hi, n = int(lo), int(hi), float(n)
        v = ((nr >= lo) & (nr <= hi)).astype(float)
        if op in ('eq', 'ge'): U.append(sp.csr_matrix(-v.reshape(1, -1))); bu.append(np.array([-n]))
        if op in ('eq', 'le'): U.append(sp.csr_matrix(v.reshape(1, -1))); bu.append(np.array([n]))
    pins = []
    if a.pin:
        i, j, lo, hi = [int(x) for x in a.pin.split(',')]
        pins = [k for k, (P, L) in enumerate(bl) if P >> i & 1 and L >> j & 1 and lo <= pc(P) <= hi]
        print('pin options', len(pins))
    bidx = {b: k for k, b in enumerate(bl)}
    for s_ in a.box:
        k_ = bidx[closed_from_rows([int(x) for x in s_.split(',')])]
        v = np.zeros(N); v[k_] = 1; U.append(sp.csr_matrix(-v.reshape(1, -1))); bu.append(np.array([-1.0]))
        print('forced box', bits(bl[k_][0]), bits(bl[k_][1]))
    c = np.ones(N); rng = np.random.default_rng(1); warm = rng.choice(N, 3000, replace=False)
    res = json.load(open(a.out)) if a.out and os.path.exists(a.out) else {}
    prev = np.zeros(0, int)
    jobs = [None] if not a.options else pins
    s, ns = [int(x) for x in a.shard.split('/')]; jobs = jobs[s::ns]
    G0 = None
    for k in jobs:
        key = 'root' if k is None else f'{bl[k][0]},{bl[k][1]}'
        if key in res: continue
        t1 = time.time(); UU, bb = list(U), list(bu)
        if k is None and pins:
            v = np.zeros(N); v[pins] = 1; UU.append(sp.csr_matrix(-v.reshape(1, -1))); bb.append(np.array([-1.0]))
            init = np.unique(np.concatenate([warm, np.array(pins)]))
        elif k is not None:
            v = np.zeros(N); v[k] = 1; UU.append(sp.csr_matrix(-v.reshape(1, -1))); bb.append(np.array([-1.0]))
            init = np.unique(np.concatenate([warm, [k], prev]).astype(int))  # prev: last option's support (warm start)
        else:
            init = warm
        obj, art, idx, r = colgen(c, sp.vstack(UU, format='csr'), np.concatenate(bb), init, log=print if a.verbose else None, method=a.lp_method)
        sup = [[int(bl[idx[t]][0]), int(bl[idx[t]][1]), float(r.x[t])] for t in range(len(idx)) if r.x[t] > 1e-7]
        prev = np.array([idx[t] for t in range(len(idx)) if r.x[t] > 1e-7] + list(idx[:0]), int)
        res[key] = dict(obj=obj, art=art, support=sup)
        if a.transfer and k is not None and obj is not None:
            if G0 is None: G0 = sp.vstack(U, format='csr')
            nb = G0.shape[0]; y = -r.ineqlin.marginals[:nb]; mu = -r.ineqlin.marginals[-1]
            base = obj - mu; load = -(G0[:, jobs].T @ y)
            ncl = 0
            for t, k2 in enumerate(jobs):
                key2 = f'{bl[k2][0]},{bl[k2][1]}'
                if key2 in res or k2 == k: continue
                bd = base + max(0.0, 1.0 - load[t])
                if bd > a.K + 1e-4: res[key2] = dict(obj=bd, by=key, bound=True); ncl += 1
            print(f'  transfer from {key}: base {base:.4f} closed {ncl}', flush=True)
        tag = 'root' if k is None else f'opt {bits(bl[k][0])} {bits(bl[k][1])}'
        print(f'{tag} obj {obj:.5f} art {art:.3g} {"> K" if obj and obj > a.K + 1e-6 else "<= K"} {time.time() - t1:.0f}s', flush=True)
        if a.out: json.dump(res, open(a.out + '.tmp', 'w')); os.replace(a.out + '.tmp', a.out)
        if a.rc_out and k is None:
            lam = r.ineqlin.marginals; red = c - (sp.vstack(UU, format='csr').T @ lam)
            gap = a.K - obj + 1e-6; keep = np.flatnonzero(red <= gap)
            with open(a.rc_out, 'w') as f:
                for t in keep: f.write(f'{bl[t][0]} {bl[t][1]} {red[t]:.6f}\n')
            print(f'rc-fix: gap {gap:.5f} keep {len(keep)} of {N} (min rc {red.min():.3g})', flush=True)


if __name__ == '__main__':
    main()

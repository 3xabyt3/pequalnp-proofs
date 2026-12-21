#!/usr/bin/env python3
# tool: AG25 common dual table for 'class 0 = H r (several r cases) + K pinned classes + F free classes cannot cover E': max t s.t. t + sum_k c_k <= w(E minus cells(r)) for every case r, every closed box load <= 1, every closed box through pin k load <= c_k; row generation; integer table floor(S*w) with exact integer caps and per-case margins
# in: --fixed 'R;R' --drop-rows 13 --cases 'R;R' --pins 'i,j;..' --free F --scale S --out F.json   out: 'val t (need > F)', RESULT line with integer caps and min case margin, JSON {E, w, table, capfree, cappin, margins}
# by: w5 2026-12-21 (4149b68c1638: h-branch vacuity, 19 r cases sharing one table)
"""Common pinned dual LP (python3 -I; stdlib + numpy + scipy).

Universe E = zero cells minus F x cols(F) for every --fixed row set F. Boxes = closed row sets of the table without
--drop-rows (360,905 with none). Variables w >= 0 on E, c_k >= 0 per pin, t:
    max t   s.t.  w(E cap box) <= 1                      every box
                  w(E cap box) - c_k <= 0                every box containing pin cell k (row i_k in U, col j_k in cols U)
                  t + sum_k c_k - w(E minus cells(r)) <= 0  every case r
If t > F, no colouring with class 0 = E cap cells(r), K classes each inside a box through its pin and F more box
classes covers E (weak duality). Integer finish (--scale S): T = floor(S*w); CAP = max box load of T, CAPk = max load
over boxes through pin k; margin(r) = T(E minus cells r) - sum CAPk - F*CAP must be > 0 for every case.
"""
import sys, json, argparse, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F25, F30 = (1 << 25) - 1, (1 << 30) - 1
ZROW = [F30 & ~m for m in M]
ZCOL = [F25 & ~sum(1 << i for i in range(25) if M[i] >> j & 1) for j in range(30)]


def cols(U):
    c = F30
    for i in range(25):
        if U >> i & 1:
            c &= ZROW[i]
    return c


def mk(xs):
    return sum(1 << i for i in xs)


def rowlist(s):
    return [int(x) for x in s.split(',') if x != ''] if s else []


def closed_sets(drop=()):
    K = F25 & ~mk(drop)
    seen = set()
    if cols(K):
        seen.add(K)
    st = [K]
    while st:
        U = st.pop()
        for j in range(30):
            V = U & ZCOL[j]
            if V and V not in seen:
                seen.add(V); st.append(V)
    return sorted(seen)


def cells_of(U):
    L = cols(U)
    return {(i, j) for i in range(25) if U >> i & 1 for j in range(30) if L >> j & 1}


def build_inc(U, L, E):
    nb = len(U)
    Rb = ((U[:, None] >> np.arange(25)) & 1).astype(np.float64)
    Cb = ((L[:, None] >> np.arange(30)) & 1).astype(np.float64)
    byrow = {}
    for k, (i, j) in enumerate(E):
        byrow.setdefault(i, []).append((j, k))
    out = None
    for i, lst in byrow.items():
        js = [j for j, _ in lst]; ks = np.array([k for _, k in lst])
        sub = sp.csr_matrix(Cb[:, js]).multiply(Rb[:, i:i + 1]).tocoo()
        p = sp.csr_matrix((sub.data, (sub.row, ks[sub.col])), shape=(nb, len(E)))
        out = p if out is None else out + p
    return out.tocsr()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed', default='')
    ap.add_argument('--drop-rows', default='')
    ap.add_argument('--cases', required=True)
    ap.add_argument('--pins', default='')
    ap.add_argument('--free', type=int, required=True)
    ap.add_argument('--scale', type=float, default=0.0)
    ap.add_argument('--init', type=int, default=4000)
    ap.add_argument('--add', type=int, default=4000)
    ap.add_argument('--maxit', type=int, default=100)
    ap.add_argument('--method', default='highs-ipm')
    ap.add_argument('--out')
    a = ap.parse_args()
    fixed = [mk(rowlist(s)) for s in a.fixed.split(';') if s]
    cov = set()
    for f in fixed:
        cov |= cells_of(f)
    E = sorted({(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1} - cov)
    n = len(E); pos = {c: k for k, c in enumerate(E)}
    pins = [tuple(int(x) for x in p.split(',')) for p in a.pins.split(';') if p]
    K = len(pins)
    sets = closed_sets(rowlist(a.drop_rows))
    U = np.array(sets, np.int64); L = np.array([cols(u) for u in sets], np.int64)
    INC = build_inc(U, L, E); nb = len(sets)
    print('cells', n, 'boxes', nb, 'pins', K, flush=True)
    blocks = [sp.hstack([INC, sp.csr_matrix((nb, K + 1))])]
    rhs = [np.ones(nb)]
    for k, (pi, pj) in enumerate(pins):
        sel = np.nonzero(((U >> pi) & 1) & ((L >> pj) & 1))[0]
        col = sp.csr_matrix((-np.ones(len(sel)), (np.arange(len(sel)), np.full(len(sel), n + k))), shape=(len(sel), n + K + 1))
        blocks.append(sp.hstack([INC[sel], sp.csr_matrix((len(sel), K + 1))]) + col)
        rhs.append(np.zeros(len(sel)))
        print('pin', (pi, pj), 'boxes through it', len(sel), flush=True)
    Afull = sp.vstack(blocks).tocsr(); bfull = np.concatenate(rhs)
    cs = [mk(rowlist(s)) for s in a.cases.split(';') if s]
    Crow = np.zeros((len(cs), n + K + 1))
    for q, S in enumerate(cs):
        cc = cells_of(S)
        Crow[q, [pos[c] for c in E if c not in cc]] = -1
        Crow[q, n:n + K] = 1
        Crow[q, n + K] = 1
    CR = sp.csr_matrix(Crow)
    obj = np.zeros(n + K + 1); obj[n + K] = -1.0
    bounds = [(0, None)] * (n + K) + [(None, None)]
    t0 = time.time()
    order = np.argsort(-np.asarray(INC.sum(1)).ravel())
    act = set(order[:a.init].tolist())
    for k in range(K):
        pass
    act = sorted(act)
    x = None
    for it in range(a.maxit):
        Aub = sp.vstack([Afull[act], CR]).tocsr(); b = np.r_[bfull[act], np.zeros(len(cs))]
        res = linprog(obj, A_ub=Aub, b_ub=b, bounds=bounds, method=a.method)
        if res.x is None:
            print('LP failed', res.status, res.message); return 2
        x = res.x
        slack = Afull @ x - bfull
        viol = np.nonzero(slack > 1e-7)[0]
        print('it', it, 'rows', len(act), 'val %.6f' % x[n + K], 'viol', len(viol), '%.0fs' % (time.time() - t0), flush=True)
        if not len(viol):
            break
        add = viol[np.argsort(-slack[viol])][:a.add]
        act = sorted(set(act) | set(add.tolist()))
    w = np.maximum(x[:n], 0); c = x[n:n + K]; t = x[n + K]
    print('val %.6f need > %d  pin caps %s' % (t, a.free, ' '.join('%.4f' % v for v in c)), flush=True)
    out = {'E': E, 'w': w.tolist(), 'val': t, 'pins': pins, 'c': c.tolist(), 'cases': a.cases}
    if a.scale:
        T = np.floor(a.scale * w + 1e-9).astype(np.int64)
        loads = INC @ T
        capfree = int(loads.max())
        cappin = []
        for (pi, pj) in pins:
            sel = np.nonzero(((U >> pi) & 1) & ((L >> pj) & 1))[0]
            cappin.append(int(loads[sel].max()) if len(sel) else 0)
        margins = []
        for S in cs:
            cc = cells_of(S)
            tot = int(sum(T[pos[e]] for e in E if e not in cc))
            margins.append(tot - sum(cappin) - a.free * capfree)
        print('RESULT scale %g capfree %d cappin %s min margin %d (all > 0: %s)' % (
            a.scale, capfree, cappin, min(margins), all(m > 0 for m in margins)), flush=True)
        out.update(table={'%d,%d' % e: int(v) for e, v in zip(E, T) if v > 0}, capfree=capfree, cappin=cappin,
                   margins=margins)
    if a.out:
        json.dump(out, open(a.out, 'w'))
    return 0


if __name__ == '__main__':
    sys.exit(main())

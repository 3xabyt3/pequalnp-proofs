#!/usr/bin/env python3
# tool: minimum fractional weight cover of the residual zero cells E by closed boxes (LP relaxation), optional row/column degree rows, optional box-count cap K, optional small-set columns; column generation with duals over the 360,905 closed boxes; prints LP value and the K-multiplier
# in: --max-cols C --shape-min 'rmin,rmax,cmin,cmax,n' --class i,j[,nrows] --fixed 'R;R:C' --avoid-cols J,.. --col-min j,n --skip-cell-rows --drop-rows --weight count|area|rows-excl:R --wscale --bonus row:A:cols --row-count i,lo,hi --slot n,avoid,maxcols,notrows --exclude-row-boxes R --row-maxpat row:k:cols --lp-method highs-ipm|highs --K --degree N --small k --small-min --out   out: 'FINAL LP <v> lambda <l>', npy of the cover duals (--out), exit 0
# by: w6 2026-12-21 fee/slot/row-count variant (b9688742c59d); linux-harvest-A 2026-12-20; w6 2026-12-21 --max-cols, --shape-min (04ccf931cebf), --fixed R:C, --avoid-cols, --col-min, --cols-only (99fc9859f2c6) (from linux/p743c/lp.py, w5/p770e/lp.py, w6/f213/lpcov.py, w6/sddc5/lp.py)
"""Min-weight fractional cover LP over closed boxes (python3 -I; self-contained: stdlib + numpy + scipy).

  min  sum_b w_b x_b   s.t.  sum_{b : cell in b} x_b >= 1   for every cell of E          (cover)
                             sum_b x_b [i in rows(b)] >= rneed_i, sum_b x_b [j in cols(b)] >= cneed_j  (--degree N)
                             sum_b x_b <= K                                               (--K)
                             sum_{small b} x_b >= 1                                       (--small-min)
E = zero cells minus cells(F) for every --fixed row set F (F x cols(F)) minus rows in --skip-cell-rows.
Boxes = closed row sets (maximal zero rectangles), --drop-rows R = closure inside the table without rows R
(p743c: --drop-rows 0).  --small k adds every row subset of size 1..k (rows not dropped) with a common zero column
as extra columns (not necessarily closed).
--weight count (1 per box) | area (|rows| |cols|) | rows-excl:R (|rows minus R| |cols|, p770e: R = 1,5).
Degree needs (--degree N): rneed_i = max(0, N - #{F in fixed : i in F}), cneed_j likewise over cols(F)
(the 'every line meets >= 3 boxes' rows of the slot LPs; with the fixed boxes counted).
Column generation: master over an active column set + one artificial per row (cost BIG), HiGHS, duals y from
ineqlin.marginals, add the most negative reduced costs w_b - y.A_b; stops when none is < -1e-9.
Output: 'FINAL LP v lambda l art a cols n';  --out saves the dual vector y (cover rows first, then degree, then K).
"""
import sys, argparse, time, itertools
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
    return out.tocsr(), Rb, Cb


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0], formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--fixed', default='')
    ap.add_argument('--skip-cell-rows', default='')
    ap.add_argument('--drop-rows', default='')
    ap.add_argument('--weight', default='count')
    ap.add_argument('--K', type=float, default=None)
    ap.add_argument('--degree', type=int, default=0)
    ap.add_argument('--small', type=int, default=0)
    ap.add_argument('--small-min', action='store_true')
    ap.add_argument('--class', dest='klass', action='append', default=[], help="'i,j[,nrows]': at least one box through cell (i,j) (with exactly nrows rows); repeatable")
    ap.add_argument('--cols-only', action='store_true', help='--degree applies to columns only')
    ap.add_argument('--avoid-cols', default='', help='drop boxes containing any of these columns')
    ap.add_argument('--col-min', action='append', default=[], help="'j,n': at least n boxes contain column j; repeatable")
    ap.add_argument('--max-cols', type=int, default=0, help='keep only boxes with at most this many columns (0 = all)')
    ap.add_argument('--shape-min', action='append', default=[], help="'rmin,rmax,cmin,cmax,n': at least n boxes with rows in [rmin,rmax] and cols in [cmin,cmax]; repeatable")
    ap.add_argument('--init', type=int, default=6000)
    ap.add_argument('--add', type=int, default=8000)
    ap.add_argument('--maxit', type=int, default=60)
    ap.add_argument('--out')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method: highs-ipm (default since 2026-12-21, IPX + crossover = basic x and exact duals), highs (old default), highs-ds')
    ap.add_argument('--exclude-row-boxes', default='', help='drop boxes whose (full-table closed) row set contains any of these rows (good r = row 2 not in r)')
    ap.add_argument('--row-count', action='append', default=[], help="'i,lo,hi': lo <= #boxes containing row i <= hi")
    ap.add_argument('--slot', default='', help="'nrows,avoid_row,maxcols,notrows': one extra slot box (duplicate columns) with exactly nrows rows, avoid_row not in it, <= maxcols cols, row set != notrows")
    ap.add_argument('--bonus', default='', help="'row,A,cols': weight += A*|cols(b) & cols| for boxes containing row (fee weight)")
    ap.add_argument('--row-maxpat', default='', help="'row:k:cols': drop boxes containing row whose cols meet the col set in more than k")
    ap.add_argument('--wscale', type=float, default=1.0, help='multiply the base weight')
    a = ap.parse_args()
    fixed = []; fcols = []
    for s_ in a.fixed.split(';'):
        if not s_: continue
        if ':' in s_:
            r_, c_ = s_.split(':'); fixed.append(mk(rowlist(r_))); fcols.append(mk(rowlist(c_)))
        else:
            fixed.append(mk(rowlist(s_))); fcols.append(cols(mk(rowlist(s_))))
    skip = rowlist(a.skip_cell_rows); drop = rowlist(a.drop_rows)
    cov = set()
    for f, fc in zip(fixed, fcols):
        cov |= {(i, j) for i in range(25) if f >> i & 1 for j in range(30) if fc >> j & 1}
    E = sorted({(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1 and i not in skip} - cov)
    n = len(E)
    sets = closed_sets(drop)
    nclosed = len(sets)
    if a.small:
        for k in range(1, a.small + 1):        # duplicates of closed sets are kept (own columns, as in p743c)
            for c in itertools.combinations([i for i in range(25) if i not in drop], k):
                s = mk(c)
                if cols(s):
                    sets.append(s)
    if a.row_maxpat:
        pr, pk, pc = a.row_maxpat.split(':'); pr = int(pr); pk = int(pk); pcm = mk(rowlist(pc))
        sets = [u for u in sets if not (u >> pr & 1 and bin(cols(u) & pcm).count('1') > pk)]
    if a.exclude_row_boxes:
        xr = mk(rowlist(a.exclude_row_boxes)); sets = [u for u in sets if not u & xr]
    nreg = len(sets); slotflag = None
    if a.slot:
        sn, sav, smc, snot = a.slot.split(':') if ':' in a.slot else a.slot.split(',', 3)
        sn = int(sn); sav = int(sav); smc = int(smc); snot = mk(rowlist(snot.replace('/', ',')))
        extra = [u for u in sets if bin(u).count('1') == sn and not u >> sav & 1 and bin(cols(u)).count('1') <= smc and u != snot]
        sets = sets + extra; slotflag = np.r_[np.zeros(nreg), np.ones(len(extra))]
        print('slot options', len(extra), flush=True)
    if a.max_cols:
        sets = [u for u in sets if bin(cols(u)).count('1') <= a.max_cols]
    if a.avoid_cols:
        av = mk(rowlist(a.avoid_cols)); sets = [u for u in sets if not cols(u) & av]
    U = np.array(sets, np.int64); L = np.array([cols(u) for u in sets], np.int64)
    INC, Rb, Cb = build_inc(U, L, E); blocks_pending = []
    nb = len(sets)
    if a.weight == 'count':
        w = np.ones(nb)
    elif a.weight == 'area':
        w = Rb.sum(1) * Cb.sum(1)
    elif a.weight.startswith('rows-excl:'):
        ex = mk(rowlist(a.weight.split(':', 1)[1]))
        w = (((U & ~ex)[:, None] >> np.arange(25)) & 1).sum(1) * Cb.sum(1)
    else:
        raise SystemExit('bad --weight')
    w = w.astype(float) * a.wscale
    if a.bonus:
        br, bA, bc = a.bonus.split(':'); br = int(br); bA = float(bA); bcm = mk(rowlist(bc))
        w = w + bA * ((U >> br) & 1) * np.array([bin(int(l) & bcm).count('1') for l in L])
    for spec in a.row_count:
        ii, lo, hi = [int(x) for x in spec.split(',')]
        ind = ((U >> ii) & 1).astype(float)
        blocks_pending.append((ind, lo, hi))
    blocks = [INC.T.tocsr()]           # cover rows: (n x nb)
    rhs = [np.ones(n)]
    if a.degree:
        rneed = [max(0, a.degree - sum(1 for f in fixed if f >> i & 1)) for i in range(25)]
        cneed = [max(0, a.degree - sum(1 for fc in fcols if fc >> j & 1)) for j in range(30)]
        if a.cols_only:
            blocks += [sp.csr_matrix(Cb.T)]; rhs += [np.array(cneed, float)]
        else:
            blocks += [sp.csr_matrix(Rb.T), sp.csr_matrix(Cb.T)]; rhs += [np.array(rneed, float), np.array(cneed, float)]
    if a.small and a.small_min:
        sm = np.zeros(nb); sm[nclosed:] = 1
        blocks.append(sp.csr_matrix(sm[None, :])); rhs.append(np.ones(1))
    for spec in a.klass:
        v = [int(x) for x in spec.split(',')]
        ind = ((U >> v[0]) & 1) & ((L >> v[1]) & 1)
        if len(v) > 2:
            ind = ind & (((U[:, None] >> np.arange(25)) & 1).sum(1) == v[2])
        blocks.append(sp.csr_matrix(ind.astype(float)[None, :])); rhs.append(np.ones(1))
    for spec in a.col_min:
        jj, nn = [int(x) for x in spec.split(',')]
        blocks.append(sp.csr_matrix(Cb[:, jj][None, :])); rhs.append(np.array([float(nn)]))
    for spec in a.shape_min:
        r0, r1, c0, c1, nn = [int(x) for x in spec.split(',')]
        nr = Rb.sum(1); nc = Cb.sum(1)
        ind = ((nr >= r0) & (nr <= r1) & (nc >= c0) & (nc <= c1)).astype(float)
        blocks.append(sp.csr_matrix(ind[None, :])); rhs.append(np.array([float(nn)]))
    for ind, lo, hi in blocks_pending:
        blocks.append(sp.csr_matrix(ind[None, :])); rhs.append(np.array([float(lo)]))
        blocks.append(sp.csr_matrix(-ind[None, :])); rhs.append(np.array([-float(hi)]))
    if slotflag is not None:
        blocks.append(sp.csr_matrix(slotflag[None, :])); rhs.append(np.ones(1))
        blocks.append(sp.csr_matrix(-slotflag[None, :])); rhs.append(-np.ones(1))
    if a.K is not None:
        blocks.append(sp.csr_matrix(-np.ones((1, nb)))); rhs.append(np.array([-a.K]))
    A = sp.vstack(blocks).tocsc()                  # A x >= r
    r = np.concatenate(rhs); m = A.shape[0]
    AT = A.T.tocsr()
    gain = np.asarray(INC.sum(1)).ravel()
    seed = set(np.argsort(-gain)[:a.init].tolist()) | set(np.argsort(w - gain)[:a.init].tolist())
    BIG = 1e5
    t0 = time.time()
    for it in range(a.maxit):
        act = sorted(seed); na = len(act)
        Aa = sp.hstack([A[:, act], sp.identity(m, format='csc')]).tocsc()
        c = np.r_[w[act], np.full(m, BIG)]
        res = linprog(c, A_ub=-Aa, b_ub=-r, bounds=(0, None), method=a.lp_method)
        if res.status != 0:
            print('LP status', res.status, res.message); return 2
        y = -res.ineqlin.marginals
        rc = w - AT @ y
        neg = [k for k in np.where(rc < -1e-9)[0] if k not in seed]
        art = float(res.x[na:].sum())
        print('it', it, 'LP %.6f' % res.fun, 'cols', na, 'neg', len(neg), 'art %.3g' % art, '%.0fs' % (time.time() - t0), flush=True)
        if not neg:
            break
        seed |= set(sorted(neg, key=lambda k: rc[k])[:a.add])
    lam = float(y[-1]) if a.K is not None else 0.0
    print('FINAL LP %.6f lambda %.6f art %.3g cols %d boxes %d cells %d' % (res.fun, lam, art, na, nb, n))
    if a.out:
        np.save(a.out, y)
    return 0


if __name__ == '__main__':
    sys.exit(main())

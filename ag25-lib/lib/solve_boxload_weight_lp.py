#!/usr/bin/env python3
# tool: cell-weight LP with closed-box load caps (the 'dual table' LP of AG25 closure proofs): max obj.w (+ row/col fee vars) s.t. w(E cap box)+fees <= cap for every closed box, optional common margin t over cases; row generation over the 360,905 closed boxes; integer table by floor(scale*w)
# in: --col-cases H;H (column-set cases) --fixed R1;R2.. (row sets removed from E) --rows-json F --drop-rows --exclude-rows --skip-cell-rows --cap --ub --obj ones|outside --case --zero-case --elig-q --fee-need N --cases R;R --stop-at --scale --out   out: "val ..." line, JSON with w and table
# by: linux-harvest-A 2026-12-20 (from linux/u16b9/lp.py, w6/s4ebb/lpc.py, w6/lpg.py, w2/lpfast.py, w2/p7abe/one.py)
"""Cell-weight LP over closed boxes (python3 -I; self-contained: stdlib + numpy + scipy).

Universe E = zero cells of the AG(2,5) 25x30 table, minus cells(F) = F x cols(F) for every --fixed row set F,
minus every cell of the --skip-cell-rows rows (or: E given explicitly with --rows-json, 25 column masks).
Boxes = closed row sets U (maximal zero rectangles U x cols(U), 360,905 of them).
  --drop-rows 18      closure inside the table without row 18 (boxes never contain it; lpfast.py family)
  --exclude-rows 1    keep only the ordinary boxes whose row set misses row 1 (lpg.py family)

MODE sum (default):  max  sum_c obj_c w_c [+ sum rdef_i f_i + sum cdef_j g_j]
   s.t. for every box (U,L):  sum_{c in E cap U x L} w_c [+ sum_{i in U} f_i + sum_{j in L} g_j] <= cap ;  0 <= w <= ub
   --obj ones | outside   (outside: obj 0 on cells(CASE), 1 elsewhere);  --case R   (a case row set: cells(R) get
   obj 0; with --zero-case also ub 0; with --fee-need N the fee variables f,g in [0,1] enter with objective
   rdef_i = max(0, N - #{F in fixed+[case] : i in F}), cdef_j likewise over the column sets)
   --elig-q  keep only boxes with |E cap box| <= |E cap box(CASE)|  (lpg.py: boxes no heavier than t)
   --cap 500 --ub 33 (cap defaults 1, ub unbounded); --obj-file npy overrides obj (any vector over sorted E)
MODE common (--cases 'R;R;..' , a ';'-separated list of case row sets, rows by commas): max t, t <= w(E minus
   cells(R_k)) for every case k, box loads <= cap  (s4ebb/lpc.py, s34eb, pe93b family).
   --col-cases 'H;H;..' (w5 12-21, 1ed23880bc2e): cases are COLUMN sets H that remove f H = rows(H) x H
   ('E H := zeros minus (f S1 u f S2 u f H)' weight pieces; give the base E with --rows-json).
Finish: loads rescaled so that max box load <= cap exactly; --scale S prints/saves T = floor(S*w+1e-9) and
re-checks max integer box load and the integer objective  (u16b9: --scale 128).
Row generation: start with the heaviest rows (--init), add the --add most violated boxes per round (HiGHS IPM).
Prints  'val <LP value> ...' and  'RESULT ...'; --out writes JSON {E, w, val, table}.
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


def rowlist(s):
    return [int(x) for x in s.split(',') if x != ''] if s else []


def cells_of(U):
    L = cols(U)
    return {(i, j) for i in range(25) if U >> i & 1 for j in range(30) if L >> j & 1}


def build_inc(U, L, E):
    """box x cell 0/1 CSR (cells = sorted list E of (i,j)) built row by row of the table."""
    nb = len(U)
    Rb = ((U[:, None] >> np.arange(25)) & 1).astype(np.int8)
    Cb = ((L[:, None] >> np.arange(30)) & 1).astype(np.int8)
    byrow = {}
    for k, (i, j) in enumerate(E):
        byrow.setdefault(i, []).append((j, k))
    ri, ci = [], []
    parts = []
    for i, lst in byrow.items():
        js = [j for j, _ in lst]; ks = np.array([k for _, k in lst])
        sub = sp.csr_matrix(Cb[:, js].astype(np.float64)).multiply(Rb[:, i:i + 1].astype(np.float64)).tocoo()
        parts.append(sp.csr_matrix((sub.data, (sub.row, ks[sub.col])), shape=(nb, len(E))))
    out = parts[0]
    for p in parts[1:]:
        out = out + p
    return out.tocsr()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0], formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--fixed', default='', help="';'-separated row sets whose boxes are removed, e.g. '0,1,5,6,13,23;3,10'")
    ap.add_argument('--rows-json', help='JSON list of 25 column masks: explicit universe E (instead of --fixed)')
    ap.add_argument('--skip-cell-rows', default='', help='rows whose cells are removed from E')
    ap.add_argument('--drop-rows', default='', help='closure inside the table without these rows')
    ap.add_argument('--exclude-rows', default='', help='drop boxes containing any of these rows')
    ap.add_argument('--cap', type=float, default=1.0)
    ap.add_argument('--ub', type=float, default=None)
    ap.add_argument('--obj', choices=['ones', 'outside'], default='ones')
    ap.add_argument('--obj-file', help='npy objective over sorted E')
    ap.add_argument('--case', help='a case row set (obj 0 on its cells, fee set, elig-q reference)')
    ap.add_argument('--zero-case', action='store_true', help='w forced 0 on cells of the case')
    ap.add_argument('--elig-q', action='store_true')
    ap.add_argument('--fee-need', type=int, default=0, help='N>0: add f_i,g_j variables, objective max(0,N-cover count)')
    ap.add_argument('--cases', help="common mode: ';'-separated case row sets")
    ap.add_argument('--col-cases', help="common mode: ';'-separated case COLUMN sets H, case removes rows(H) x H")
    ap.add_argument('--scale', type=float, default=0.0)
    ap.add_argument('--init', type=int, default=3000)
    ap.add_argument('--add', type=int, default=3000)
    ap.add_argument('--stop-at', type=float, default=None, help='sum mode: stop once the normalised objective reaches this value')
    ap.add_argument('--maxit', type=int, default=100)
    ap.add_argument('--method', default='highs-ipm')
    ap.add_argument('--out')
    a = ap.parse_args()

    fixed = [mk(rowlist(s)) for s in a.fixed.split(';') if s]
    skip = rowlist(a.skip_cell_rows)
    board = {(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1 and i not in skip}
    if a.rows_json:
        req = json.load(open(a.rows_json))
        E = sorted((i, j) for i in range(25) for j in range(30) if req[i] >> j & 1)
    else:
        cov = set()
        for f in fixed:
            cov |= cells_of(f)
        E = sorted(board - cov)
    n = len(E); pos = {c: k for k, c in enumerate(E)}
    sets = closed_sets(rowlist(a.drop_rows))
    ex = mk(rowlist(a.exclude_rows))
    sets = [U for U in sets if not U & ex]
    U = np.array(sets, np.int64); L = np.array([cols(u) for u in sets], np.int64)
    INC = build_inc(U, L, E)
    q = np.asarray(INC.sum(1)).ravel()
    case = mk(rowlist(a.case)) if a.case is not None else None
    ccells = cells_of(case) if case is not None else set()
    fee = a.fee_need > 0
    nv = n + (55 if fee else 0)
    if fee:
        P = sp.csr_matrix(((U[:, None] >> np.arange(25)) & 1).astype(float))
        Q = sp.csr_matrix(((L[:, None] >> np.arange(30)) & 1).astype(float))
        A = sp.hstack([INC, P, Q]).tocsr()
    else:
        A = INC
    elig = np.arange(len(sets))
    if a.elig_q:
        assert case is not None
        qt = int(q[sets.index(case)]) if case in sets else len({c for c in ccells if c in pos})
        elig = np.nonzero(q <= qt)[0]
    A = A[elig]
    common = a.cases is not None or a.col_cases is not None
    if common:
        if a.col_cases:
            cs = [mk(rowlist(s)) for s in a.col_cases.split(';') if s]
        else:
            cs = [mk(rowlist(s)) for s in a.cases.split(';') if s]
        Crow = np.zeros((len(cs), n + 1))
        for k, S in enumerate(cs):
            if a.col_cases:
                rS = mk([i for i in range(25) if all(ZROW[i] >> j & 1 for j in range(30) if S >> j & 1)])
                cc = {(i, j) for i in range(25) if rS >> i & 1 for j in range(30) if S >> j & 1}
            else:
                cc = cells_of(S)
            Crow[k, [pos[c] for c in E if c not in cc]] = -1
            Crow[k, n] = 1
        obj = np.zeros(n + 1); obj[n] = -1.0
        bounds = [(0, a.ub)] * n + [(0, None)]
        Afull = sp.hstack([A, sp.csr_matrix((A.shape[0], 1))]).tocsr()
        CR = sp.csr_matrix(Crow)
    else:
        if a.obj_file:
            ov = np.load(a.obj_file).astype(float)
        elif a.obj == 'outside':
            ov = np.array([0.0 if c in ccells else 1.0 for c in E])
        else:
            ov = np.ones(n)
        ubv = np.array([0.0 if (a.zero_case and c in ccells) else (a.ub if a.ub is not None else np.inf) for c in E])
        obj = ov
        bounds = list(zip(np.zeros(n), ubv))
        if fee:
            fixed_sets = fixed + ([case] if case is not None else [])
            rdef = [max(0, a.fee_need - sum(1 for f in fixed_sets if f >> i & 1)) for i in range(25)]
            cdef = [max(0, a.fee_need - sum(1 for f in fixed_sets if cols(f) >> j & 1)) for j in range(30)]
            obj = np.r_[ov, rdef, cdef].astype(float)
            bounds += [(0, 1.0)] * 55
        Afull = A
    t0 = time.time()
    order = np.argsort(-np.asarray(A[:, :n].sum(1)).ravel())
    act = list(order[:a.init]); nA = A.shape[0]
    for it in range(a.maxit):
        As = Afull[act]
        if common:
            Aub = sp.vstack([As, CR]).tocsr(); b = np.r_[np.full(len(act), a.cap), np.zeros(len(cs))]; c = obj
        else:
            Aub = As; b = np.full(len(act), a.cap); c = -obj
        res = linprog(c, A_ub=Aub, b_ub=b, bounds=bounds, method=a.method)
        if res.x is None:
            print('LP failed', res.status, res.message); return 2
        x = res.x
        lhs = Afull @ x
        viol = np.nonzero(lhs > a.cap + 1e-7)[0]
        val = -res.fun if common else float(-res.fun)
        print('it', it, 'rows', len(act), 'val %.6f' % val, 'viol', len(viol), '%.0fs' % (time.time() - t0), flush=True)
        if not len(viol):
            break
        if a.stop_at is not None and not common and float(obj @ x) / max(a.cap, float(lhs.max())) * a.cap >= a.stop_at:
            print('stop-at reached'); break
        act = sorted(set(act) | set(viol[np.argsort(-lhs[viol])][:a.add].tolist()))
    w = x[:n]
    mx = max(a.cap, float(lhs.max()))
    scale_back = a.cap / mx
    wn = w * scale_back
    if common:
        val = x[n] * scale_back
    else:
        val = float(obj @ (x * scale_back))
    print('val %.9f boxes %d cells %d maxload %.6g seconds %.0f' % (val, len(sets), n, lhs.max(), time.time() - t0))
    tab = None
    if a.scale > 0:
        T = np.floor(a.scale * wn + 1e-9).astype(np.int64)
        ml = int((INC @ T).max())
        tab = {'%d,%d' % c: int(T[k]) for k, c in enumerate(E) if T[k] > 0}
        print('table total', int(T.sum()), 'nonzero', len(tab), 'max integer box load', ml, 'cap*scale', a.cap * a.scale)
    dual = None
    if not common and getattr(res, 'ineqlin', None) is not None:
        y = -res.ineqlin.marginals; z = -res.upper.marginals
        ubs = np.array([b[1] for b in bounds], float)
        dobj = a.cap * float(y.sum()) + float(sum(ubs[k] * z[k] for k in range(len(z)) if np.isfinite(ubs[k])))
        dual = {'dual_obj': dobj, 'boxes': [[int(U[elig[act[k]]]), float(y[k])] for k in range(len(act)) if y[k] > 1e-12],
                'z': {'%d,%d' % E[k]: float(z[k]) for k in range(n) if z[k] > 1e-12}}
        print('dual objective %.9f (boxes with y>0: %d, cells with z>0: %d)' % (dobj, len(dual['boxes']), len(dual['z'])))
    if a.out:
        json.dump({'E': [list(c) for c in E], 'w': wn.tolist(), 'val': val, 'table': tab, 'dual': dual}, open(a.out, 'w'))
    print('RESULT', 'val=%.9f' % val)
    return 0


if __name__ == '__main__':
    sys.exit(main())

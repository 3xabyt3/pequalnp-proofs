#!/usr/bin/env python3
# tool: fast per-option census of the AG25 residual cover LP with one forced box per option (x_B >= 1 as a column lower bound): ONE persistent HiGHS model (warm dual simplex between options) over a column pool, full pricing over all 360,905 maximal boxes after each solve (negative reduced cost -> add columns, resolve), so every reported value is the exact LP optimum over all boxes; side rows: degree, Σ|rows|·x >= S; sharded, resumable JSON {key "P,L": obj}
# in: --fixed-rows 'R;R' --pin i,j,lo,hi [--pin-cols lo,hi] [--rowsum-min S] [--deg 3] [--K 12] [--shard s/n] --out res.json [--seed-json f.json ...] [--budget s]   out: 'opt <P,L> obj v' lines, summary 'DONE n low m' ; JSON
# by: w2 2026-12-21 (019fa76dda7e, 5290-option pin census; ~25 s/option with scipy colgen before)
import sys, os, json, time, struct, argparse
import numpy as np, scipy.sparse as sp
sys.path.insert(0, '_pylib_highs')
import highspy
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
    return sum(1 << i for i in range(25) if ZROW[i] & L == L), L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed-rows', default=''); ap.add_argument('--pin', required=True); ap.add_argument('--pin-cols', default='')
    ap.add_argument('--rowsum-min', type=float); ap.add_argument('--deg', type=int, default=3); ap.add_argument('--K', type=float, default=12)
    ap.add_argument('--shard', default='0/1'); ap.add_argument('--out', required=True); ap.add_argument('--seed-json', action='append', default=[])
    ap.add_argument('--budget', type=float, default=1e9); ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--blocks', default=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'data', 'blocks.bin'))
    a = ap.parse_args(); t00 = time.time()
    fixed = [closed_from_rows([int(x) for x in s.split(',')]) for s in a.fixed_rows.split(';') if s.strip()]
    raw = open(a.blocks, 'rb').read(); n = struct.unpack_from('<I', raw)[0]
    v = struct.unpack_from('<%dI' % (2 * n), raw, 4); bl = [(v[2 * k], v[2 * k + 1]) for k in range(n)]; N = n
    zeros = [(i, j) for i in range(25) for j in range(30) if ZROW[i] >> j & 1]
    fcov = set()
    for P, L in fixed: fcov |= {(i, j) for i in bits(P) for j in bits(L)}
    resid = [c for c in zeros if c not in fcov]; rid = {c: t for t, c in enumerate(resid)}; nres = len(resid)
    rneed = [a.deg - sum(1 for P, L in fixed if P >> r & 1) for r in range(25)]
    cneed = [a.deg - sum(1 for P, L in fixed if L >> r & 1) for r in range(30)]
    rr = [r for r in range(25) if rneed[r] > 0]; cr = [r for r in range(30) if cneed[r] > 0]
    rpos = {r: nres + t for t, r in enumerate(rr)}; cpos = {r: nres + len(rr) + t for t, r in enumerate(cr)}
    nrow = nres + len(rr) + len(cr) + (1 if a.rowsum_min is not None else 0)
    rlo = np.array([1.0] * nres + [rneed[r] for r in rr] + [cneed[r] for r in cr] + ([a.rowsum_min] if a.rowsum_min is not None else []), float)
    I, J, V = [], [], []
    for k, (P, L) in enumerate(bl):
        ps, ls = bits(P), bits(L)
        for i in ps:
            for j in ls:
                t = rid.get((i, j))
                if t is not None: I.append(t); J.append(k); V.append(1.0)
            if i in rpos: I.append(rpos[i]); J.append(k); V.append(1.0)
        for j in ls:
            if j in cpos: I.append(cpos[j]); J.append(k); V.append(1.0)
        if a.rowsum_min is not None: I.append(nrow - 1); J.append(k); V.append(float(len(ps)))
    A = sp.csc_matrix((V, (I, J)), shape=(nrow, N)); AT = A.T.tocsr()
    i0, j0, lo, hi = [int(x) for x in a.pin.split(',')]
    pins = [k for k, (P, L) in enumerate(bl) if P >> i0 & 1 and L >> j0 & 1 and lo <= pc(P) <= hi]
    if a.pin_cols:
        cl, ch = [int(x) for x in a.pin_cols.split(',')]; pins = [k for k in pins if cl <= pc(bl[k][1]) <= ch]
    s, ns = [int(x) for x in a.shard.split('/')]; jobs = pins[s::ns]
    res = json.load(open(a.out)) if os.path.exists(a.out) else {}
    for f in a.seed_json:
        for kk, vv in json.load(open(f)).items():
            if not (isinstance(vv, dict) and vv.get('bound')): res.setdefault(kk, vv if isinstance(vv, (int, float)) else vv['obj'])
    res = {kk: (vv['obj'] if isinstance(vv, dict) else vv) for kk, vv in res.items()}
    print(f'blocks {N} rows {nrow} pins {len(pins)} shard jobs {len(jobs)} done {sum(1 for k in jobs if f"{bl[k][0]},{bl[k][1]}" in res)} build {time.time()-t00:.0f}s', flush=True)
    H = highspy.Highs(); H.setOptionValue('output_flag', False); H.setOptionValue('threads', 1)
    inf = highspy.kHighsInf
    lp = highspy.HighsLp(); lp.num_row_ = nrow; lp.num_col_ = 0
    lp.row_lower_ = rlo; lp.row_upper_ = np.full(nrow, inf)
    lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lp.a_matrix_.start_ = np.zeros(1, np.int32)
    H.passModel(lp)
    inpool = np.full(N, -1, np.int64); pool = []
    def addcols(ks):
        ks = [k for k in ks if inpool[k] < 0]
        if not ks: return
        sub = A[:, ks].tocsc()
        H.addCols(len(ks), np.ones(len(ks)), np.zeros(len(ks)), np.full(len(ks), inf), sub.nnz, sub.indptr[:-1].astype(np.int32), sub.indices.astype(np.int32), sub.data)
        for k in ks: inpool[k] = len(pool); pool.append(k)
    rng = np.random.default_rng(1); addcols(list(rng.choice(N, 4000, replace=False)) + pins[:0])
    prev = None; nd = 0; nlow = 0
    for k in jobs:
        key = f'{bl[k][0]},{bl[k][1]}'
        if key in res: continue
        if time.time() - t00 > a.budget or (a.limit and nd >= a.limit): break
        t1 = time.time(); addcols([k])
        if prev is not None: H.changeColBounds(int(inpool[prev]), 0.0, inf)
        H.changeColBounds(int(inpool[k]), 1.0, inf); prev = k
        for it in range(200):
            H.run()
            st = H.getModelStatus()
            if st != highspy.HighsModelStatus.kOptimal:
                # infeasible on the pool: add the most useful random columns
                addcols(list(rng.choice(N, 3000, replace=False))); continue
            y = np.array(H.getSolution().row_dual)
            rc = 1.0 - AT @ y
            neg = np.flatnonzero(rc < -1e-9)
            neg = neg[inpool[neg] < 0]
            if len(neg) == 0: break
            addcols(list(neg[np.argsort(rc[neg])[:max(300, len(neg) // 5)]]))
        obj = H.getInfo().objective_function_value
        res[key] = obj; nd += 1; low = obj <= a.K + 1e-6; nlow += low
        print(f'opt {key} obj {obj:.5f} {"<= K" if low else "> K"} it {it} pool {len(pool)} {time.time()-t1:.1f}s', flush=True)
        if nd % 20 == 0:
            json.dump(res, open(a.out + '.tmp', 'w')); os.replace(a.out + '.tmp', a.out)
    json.dump(res, open(a.out + '.tmp', 'w')); os.replace(a.out + '.tmp', a.out)
    left = sum(1 for k in jobs if f'{bl[k][0]},{bl[k][1]}' not in res)
    print(f'{"DONE" if not left else "INCOMPLETE"} shard {a.shard} solved {nd} low {nlow} left {left} {time.time()-t00:.0f}s', flush=True)


if __name__ == '__main__':
    main()

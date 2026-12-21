#!/usr/bin/env python3
# tool: AG25 cover LP with AREA side rows by column generation: min Σx over closed boxes covering E minus a class-0 region (E = zeros minus --fixed boxes), s.t. Σ w_S(b)·x >= need_S for each area row S (w_S(b) = |R_b \ S|·|C_b|), optional pin rows (Σ_{b∋cell, |C_b|>=c} x >= 1); per class-0 case r (cells H r = E ∩ r × cols(r) removed, need_S lowered by |X0 \ S|·|Y0|)
# in: --fixed 'R;R' --cases 'r;r' (or --cases-file) --area 'S:need;S:need' (S '-' = empty, e.g. '-:571;1:557;5:557;1,5:544') [--pin 'i,j,mincols'] [--K 11] [--shard s/n] [--out res.json]   out: 'case <r> obj v' lines, summary min / #<=K
# by: w2 2026-12-21 (f8c4feae4749, 12-class colouring piece of mask 2098210 with area hypotheses)
import sys, json, time, struct, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
ZROW = [F30 & ~m for m in M]


def cols_of(rows):
    L = F30
    for i in rows: L &= ZROW[i]
    return L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed', default=''); ap.add_argument('--cases', default=''); ap.add_argument('--cases-file', default='')
    ap.add_argument('--area', default=''); ap.add_argument('--pin', action='append', default=[])
    ap.add_argument('--K', type=float, default=11); ap.add_argument('--shard', default='0/1'); ap.add_argument('--out', default='')
    ap.add_argument('--blocks', default=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'data', 'blocks.bin'))
    a = ap.parse_args(); t0 = time.time()
    raw = open(a.blocks, 'rb').read(); n = struct.unpack_from('<I', raw)[0]
    v = np.array(struct.unpack_from('<%dI' % (2 * n), raw, 4), np.int64)
    rm, cm = v[0::2], v[1::2]
    RB = ((rm[:, None] >> np.arange(25)) & 1).astype(bool); CB = ((cm[:, None] >> np.arange(30)) & 1).astype(bool)
    nr, nc = RB.sum(1), CB.sum(1)
    fixed = []
    for s in a.fixed.split(';'):
        if s.strip():
            R = [int(x) for x in s.split(',')]; fixed.append((set(R), cols_of(R)))
    inE = lambda i, j: (ZROW[i] >> j & 1) and not any(i in R and L >> j & 1 for R, L in fixed)
    E = [(i, j) for i in range(25) for j in range(30) if inE(i, j)]
    eid = {c: k for k, c in enumerate(E)}
    rr, cc = [], []
    for k, (i, j) in enumerate(E):
        idx = np.nonzero(RB[:, i] & CB[:, j])[0]; rr.append(np.full(len(idx), k)); cc.append(idx)
    Cell = sp.csr_matrix((np.ones(sum(len(x) for x in rr)), (np.concatenate(rr), np.concatenate(cc))), shape=(len(E), n))
    arows = []
    for s in a.area.split(';'):
        if not s.strip(): continue
        S, need = s.split(':'); S = [] if S.strip() == '-' else [int(x) for x in S.split(',')]
        w = (nr - RB[:, S].sum(1)) * nc if S else nr * nc
        arows.append((S, float(need), w.astype(float)))
    pins = []
    for p in a.pin:
        i, j, mc = [int(x) for x in p.split(',')]; pins.append(((RB[:, i] & CB[:, j] & (nc >= mc)).astype(float)))
    cases = [x for x in (open(a.cases_file).read() if a.cases_file else a.cases).replace('\n', ';').split(';') if x.strip()]
    si, sn = [int(x) for x in a.shard.split('/')]
    res = {}
    print('E', len(E), 'boxes', n, 'cases', len(cases), 'build %.0fs' % (time.time() - t0), flush=True)
    pool = set()
    for ci, cs in enumerate(cases):
        if ci % sn != si: continue
        r = [int(x) for x in cs.split(',')]; Cr = cols_of(r)
        H = [(i, j) for i in r for j in range(30) if Cr >> j & 1 and inE(i, j)]
        X0 = sorted({i for i, j in H}); Y0 = len({j for i, j in H})
        live = np.ones(len(E), bool)
        for c in H: live[eid[c]] = False
        need = [(S, nd - len([i for i in X0 if i not in S]) * Y0, w) for S, nd, w in arows]
        Cl = Cell[live]
        if not pool:
            # seed: greedy boxes covering live cells
            red = np.asarray(Cl.sum(0)).ravel(); pool |= set(np.argsort(-red)[:3000].tolist())
        it = 0
        while True:
            it += 1
            P = np.array(sorted(pool))
            Aub = [-Cl[:, P]]; bub = [-np.ones(Cl.shape[0])]
            for S, nd, w in need: Aub.append(sp.csr_matrix(-w[P][None])); bub.append([-nd])
            for pv in pins: Aub.append(sp.csr_matrix(-pv[P][None])); bub.append([-1.0])
            A = sp.vstack(Aub).tocsr(); b = np.concatenate([np.asarray(x, float) for x in bub])
            lp = linprog(np.ones(len(P)), A_ub=A, b_ub=b, bounds=(0, None), method='highs')
            if lp.status != 0:
                # infeasible on pool: add best boxes for area / pins
                add = set(np.argsort(-arows[0][2])[:2000].tolist()) if arows else set()
                for pv in pins: add |= set(np.nonzero(pv)[0][:500].tolist())
                if add <= pool: print('case', cs, 'INFEASIBLE', flush=True); res[cs] = 99.0; break
                pool |= add; continue
            y = -lp.ineqlin.marginals  # >= 0
            ny = Cl.shape[0]; u = y[:ny]; k = ny
            rc = 1.0 - Cl.T @ u
            for S, nd, w in need: rc -= y[k] * w; k += 1
            for pv in pins: rc -= y[k] * pv; k += 1
            neg = np.nonzero(rc < -1e-9)[0]
            if len(neg) == 0 or it > 60:
                res[cs] = float(lp.fun); print('case', cs, 'obj %.5f' % lp.fun, '> K' if lp.fun > a.K + 1e-6 else '<= K', 'it', it, 'pool', len(pool), '%.0fs' % (time.time() - t0), flush=True)
                break
            pool |= set(neg[np.argsort(rc[neg])[:3000]].tolist())
        if a.out: json.dump(res, open(a.out, 'w'))
    vals = list(res.values())
    if vals: print('DONE cases', len(vals), 'min %.5f' % min(vals), 'low', sum(x <= a.K + 1e-6 for x in vals))


if __name__ == '__main__':
    main()

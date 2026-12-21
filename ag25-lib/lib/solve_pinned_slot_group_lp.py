#!/usr/bin/env python3
# tool: AG25 pinned-slot cover LP: fixed boxes + K pinned slots (each one maximal block through its pin cell, optional required/forbidden rows, card, R1-style group = smallest extra rows) + F free slots; min total free weight by column generation over all 360,905 maximal blocks, cover every residual zero cell, row/col degree >= deg; free weight > F refutes the case/group
# in: --fixed 'R:C;R' (rows:cols explicit, or rows = closed box) --pins 'i,j;..' --slot-has 'k:r,r;..' --slot-not 'k:r;..' --slot-card 'k:n;..' (or 'k:<=n' / 'k:>=n') --group 'k:pinrow:a,b' --free F --deg 3 [--dual-out f.npz] [--groups-file G --group-slot 1 --group-pin 12 --out-prefix P: one model, one MIN FREE line per group] [--lp-method highs-ipm|highs|highs-ds (alias --method; default highs-ipm)]   out: 'MIN FREE WEIGHT <v> art <a> (need <= F) <secs>'
# by: w6 2026-12-20, w5 2026-12-21 (card <=/>=) (generalises w5/ud17d/lpd.py, d17de8ac33f6 / 8dc8c45789fc pair-group sweeps; colgen solve inlined from lib/lp/solve_colgen_lp.py)
"""Example (e2d2efbcf4d4, mask 663584 |R1|=4, c case (8,10), R1 pair group (0,1), 0 not in R0):
  python3 -I solve_pinned_slot_group_lp.py --fixed '0,1,5,6,13,23:2,4,7,8,12,19,23,24,28;5,13,17,19;2,5,8,10' \
     --pins '11,7;12,12;14,24;17,27;20,9' --slot-not '0:0' --slot-card '1:4' --group '1:12:0,1' --free 6 --deg 3
Slots are pinned slots 0..K-1 (one block each, = 1 by an equality row) plus a pool of free blocks of cost 1.
'need <= F': an integer cover with F free slots needs MIN FREE WEIGHT <= F, so a value > F excludes the case."""
import sys, time, argparse
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25 as g


def solve(c, Aub, bub, Aeq, beq, init=3000, BIG=1000.0, tol=1e-9, maxit=200, log=None, allowed=None, init_idx=None, method='highs-ipm'):
    Aub = sp.csc_matrix(Aub); Aeq = sp.csc_matrix(Aeq); nv = Aub.shape[1]; mu, me = Aub.shape[0], Aeq.shape[0]
    rng = np.random.default_rng(1)
    act = np.zeros(nv, bool); act[rng.choice(nv, min(init, nv), replace=False)] = True
    if init_idx is not None:
        act[:] = False; act[init_idx] = True
    if allowed is not None:
        act &= allowed
    Sub = -sp.identity(mu, format='csc')
    for it in range(maxit):
        idx = np.flatnonzero(act)
        A1 = sp.hstack([Aub[:, idx], Sub, sp.csc_matrix((mu, 2 * me))], format='csc')
        E1 = sp.hstack([Aeq[:, idx], sp.csc_matrix((me, mu)), sp.identity(me, format='csc'), -sp.identity(me, format='csc')], format='csc')
        cc = np.concatenate([c[idx], np.full(mu + 2 * me, BIG)])
        r = linprog(cc, A_ub=A1, b_ub=bub, A_eq=E1, b_eq=beq, bounds=(0, None), method=method)
        lam = r.ineqlin.marginals
        red = c - (Aub.T @ lam) - (Aeq.T @ r.eqlin.marginals)
        red[act] = 0
        if allowed is not None:
            red[~allowed] = 0
        neg = np.flatnonzero(red < -tol)
        art = r.x[len(idx):].sum()
        if log:
            log(f'it {it} cols {len(idx)} obj {r.fun:.6f} art {art:.3g} negrc {len(neg)} minrc {red.min():.4g}')
        if len(neg) == 0:
            return r.fun, art, idx, r
        k = neg[np.argsort(red[neg])[:max(2000, len(idx) // 4)]]
        act[k] = True
    return None, None, idx, r


def rm(L): return sum(1 << int(i) for i in L)
def ints(s): return [int(t) for t in s.split(',') if t != '']


def kv(s):
    out = {}
    for part in (s or '').split(';'):
        if part.strip():
            k, v = part.split(':', 1); out.setdefault(int(k), []).append(v)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fixed', required=True); ap.add_argument('--pins', required=True)
    ap.add_argument('--slot-has', default=''); ap.add_argument('--slot-not', default='')
    ap.add_argument('--slot-card', default=''); ap.add_argument('--group', default='')
    ap.add_argument('--free', type=int, required=True); ap.add_argument('--deg', type=int, default=3)
    ap.add_argument('--dual-out', default='')
    ap.add_argument('--groups-file', default='', help="one group per line 'a,b' for slot --group-slot (pin row --group-pin); one model, warm start; prints one MIN FREE line per group")
    ap.add_argument('--group-slot', type=int, default=1); ap.add_argument('--group-pin', type=int, default=12)
    ap.add_argument('--lp-method', '--method', dest='method', default='highs-ipm', help='scipy linprog method: highs-ipm (default since 2026-12-21, IPX + crossover = basic x and exact duals), highs (old default), highs-ds')
    ap.add_argument('--out-prefix', default='', help='with --groups-file: also write <prefix><group>.out with the MIN FREE line')
    a = ap.parse_args()
    pc = g.pc; Z = sorted(g.ZEROS); zi = {c: t for t, c in enumerate(Z)}
    fixed = []
    for f in a.fixed.split(';'):
        if ':' in f:
            r, c = f.split(':'); fixed.append((rm(ints(r)), rm(ints(c))))
        else:
            fixed.append(g.box(rm(ints(f))))
    pins = [tuple(ints(p)) for p in a.pins.split(';')]
    has = {k: rm(sum((ints(v) for v in vs), [])) for k, vs in kv(a.slot_has).items()}
    nots = {k: rm(sum((ints(v) for v in vs), [])) for k, vs in kv(a.slot_not).items()}
    card = {k: (vs[0][:2], int(vs[0][2:])) if vs[0][:2] in ('<=', '>=') else ('==', int(vs[0])) for k, vs in kv(a.slot_card).items()}
    grp = {}
    for k, vs in kv(a.group).items():
        pr, rows = vs[0].split(':'); grp[k] = (int(pr), ints(rows))
    allb = list(g.blocks())
    hit = lambda b, c: b[0] >> c[0] & 1 and b[1] >> c[1] & 1

    def okslot(k, b):
        if not hit(b, pins[k]): return False
        if k in has and b[0] & has[k] != has[k]: return False
        if k in nots and b[0] & nots[k]: return False
        if k in card and not {'==': pc(b[0]) == card[k][1], '<=': pc(b[0]) <= card[k][1], '>=': pc(b[0]) >= card[k][1]}[card[k][0]]: return False
        if k in grp:
            pr, rows = grp[k]
            ex = [i for i in range(25) if b[0] >> i & 1 and i != pr]
            if ex[:len(rows)] != rows: return False
        return True
    groups = [[n for n, b in enumerate(allb) if okslot(k, b)] for k in range(len(pins))]
    groups.append(list(range(len(allb))))
    off = np.cumsum([0] + [len(x) for x in groups]); nv = off[-1]; ng = len(groups)
    print('blocks', len(allb), 'slot options', [len(x) for x in groups[:-1]], flush=True)
    if min(len(x) for x in groups[:-1]) == 0:
        print('MIN FREE WEIGHT inf art 0 (need <= %d) 0 (empty slot)' % a.free, flush=True); return
    R = []; C = []; cvec = np.zeros(nv)
    for gi, gr in enumerate(groups):
        for t, n in enumerate(gr):
            v = off[gi] + t; b = allb[n]; cvec[v] = 1.0 if gi == ng - 1 else 0.0
            for c in g.cells(b): R.append(zi[c]); C.append(v)
            for p in range(25):
                if b[0] >> p & 1: R.append(600 + p); C.append(v)
            for j in range(30):
                if b[1] >> j & 1: R.append(625 + j); C.append(v)
    Mx = sp.csr_matrix((-np.ones(len(R)), (R, C)), shape=(655, nv))
    Aeq = sp.lil_matrix((ng - 1, nv))
    for gi in range(ng - 1): Aeq[gi, off[gi]:off[gi + 1]] = 1
    Aeq = Aeq.tocsr()
    covered = set().union(*[set(g.cells(b)) for b in fixed]); keep = [zi[x] for x in Z if x not in covered]
    rowneed = [max(0, a.deg - sum(f[0] >> p & 1 for f in fixed)) for p in range(25)]
    colneed = [max(0, a.deg - sum(f[1] >> j & 1 for f in fixed)) for j in range(30)]
    Aub = Mx[keep + list(range(600, 655)), :].tocsr()
    bub = np.array([-1.0] * len(keep) + [-x for x in rowneed] + [-x for x in colneed])
    print('residual', len(keep), flush=True)
    if not a.groups_file:
        t = time.time(); obj, art, idx, r = solve(cvec, Aub, bub, Aeq, np.ones(ng - 1), log=lambda m: print(m, flush=True), method=a.method)
        print('MIN FREE WEIGHT', obj, 'art', art, '(need <= %d)' % a.free, round(time.time() - t, 1), flush=True)
        if a.dual_out and obj is not None:
            np.savez(a.dual_out, ineq=r.ineqlin.marginals, eq=r.eqlin.marginals, keep=np.array(keep), obj=obj)
        return
    k = a.group_slot; base = groups[k]; prev = None
    for line in open(a.groups_file):
        gname = line.strip()
        if not gname: continue
        rows = ints(gname)
        allowed = np.ones(nv, bool); ok_any = False
        for t, n in enumerate(base):
            ex = [i for i in range(25) if allb[n][0] >> i & 1 and i != a.group_pin]
            okg = ex[:len(rows)] == rows; allowed[off[k] + t] = okg; ok_any |= okg
        t0 = time.time()
        if not ok_any:
            line_out = 'MIN FREE WEIGHT inf art 0 (need <= %d) 0 group %s empty' % (a.free, gname)
        else:
            init_idx = None
            if prev is not None:
                init_idx = np.union1d(prev, np.flatnonzero(allowed[off[k]:off[k + 1]]) + off[k])
            obj, art, idx, r = solve(cvec, Aub, bub, Aeq, np.ones(ng - 1), allowed=allowed, init_idx=init_idx, method=a.method)
            sup = idx[r.x[:len(idx)] > 1e-9] if obj is not None else idx
            prev = np.union1d(sup, idx[cvec[idx] == 0][:0]) if prev is None else np.union1d(sup, prev[:0])
            prev = np.union1d(prev, idx)  # keep the whole active set as warm start
            line_out = 'MIN FREE WEIGHT %s art %s (need <= %d) %.1f group %s' % (obj, art, a.free, time.time() - t0, gname)
        print(line_out, flush=True)
        if a.out_prefix:
            open(a.out_prefix + gname + '.out', 'w').write(line_out + '\n')

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""round.py — max-margin integer certificate tables for AG25 LP-dual proofs (python3 -I).

The exact integer check every closure generator (gen_closure / multi_gen / mc_gen) performs on a table w:
    w integer, lb ≤ w ≤ ub on the variable cells, w = 0 elsewhere (non-ok cells, forced-zero cells),
    load(B) = Σ_{(i,j) ∈ B} w_ij ≤ CAP for every maximal block B (360,905 = all closed V, w ≥ 0 so this is
    exactly "∀ closed V, load ≤ CAP", the DFS statement),
    and for each case c the table serves:  obj_c · w ≥ rhs_c      (strict "LO < Σ" is stored as rhs = LO + 1).
margin_c(w) = obj_c · w − rhs_c; a case closes iff margin ≥ 0.

Problem file (JSON, written by adapt.py):
  {"name", "cap", "ub": int|null, "cells": [i*30+j variable cells], "zero": [...], "one": [cells needing ≥ 1],
   "cases": [{"id", "obj": {"cell": coef}, "rhs"}], "lp": {case_id: {"t": LP margin, "w": {"cell": real}}} (optional)}

Methods for one group of cases (one table):
  lp      max-min LP (max t, obj_c·w − rhs_c ≥ t ∀ c ∈ group), cutting planes over the blocks (HiGHS).
  floor   floor(w_LP) + greedy +1 repair on the worst case (= reserve_gen.round_table; the old path).
  milp    max t over INTEGER w (scipy.optimize.milp / HiGHS), lazy block rows: every block that could exceed CAP
          inside the search box is a row (box = [floor(y)−r, ceil(y)+r] around the LP point; r = --radius);
          violated blocks outside the box cannot occur, so the result is exact; always re-checked on all blocks.
  greedy  fallback when the MILP finds nothing in its time: floor + raise the tightest coordinates while feasible.
Scale: for families whose statement fixes the scale (reserve, residual478: CAP is in the statement) the scale is 1.
For real-weight families (`w ≤ T`, ℝ statements) pass --scales s1,s2,…: CAP and rhs are scaled (homogeneous form,
rhs/cap ratio fixed) and the smallest scale whose MILP margin ≥ 0 is kept.

Multi-case (cover): case "hint" groups (e.g. the (p, l) line) are tried whole first; otherwise greedy max-min LP
  growth (seed = hardest case; add every case the LP point serves with margin ≥ tau, else the best remaining case
  if the group LP stays ≥ tau; stop after 4 rejections), MILP, drop the worst case while the integer margin < 0;
  repeat on the cases left; final greedy set cover over all tables. reduce: dissolve the smallest group into others.
  merge: union of several runs' tables (cover --group chunks run in parallel), each case to its best table.

CLI:
  round.py PROB.json --out DIR [--mode per|cover|group|reduce|merge] [--group id1,id2,…] [--src DIRS] [--jobs 5] [--time 60]
           [--radius 2] [--tau 15] [--scales 1]
Writes DIR/tables/<k>.json ({"i,j": v}), DIR/assign.json ({case_id: k}), DIR/report.json (margins per case:
LP, floor, milp; K; times).  Always run verify.py PROB.json DIR afterwards (round.py also self-checks).
"""
import argparse, json, os, sys, time

import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
INC_NPZ = os.path.join(os.path.dirname(HERE), 'pipeline', 'data', 'inc750.npz')
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]


def okcell(x):
    return (M[x // 30] >> (x % 30)) & 1 == 0


def inc750():
    """CSR (360,905 maximal blocks) × 750 cells, from the pipeline cache (read only)."""
    if os.path.exists(INC_NPZ):
        return sp.load_npz(INC_NPZ).tocsr().astype(np.int64)
    sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
    import ag25 as g
    r, c = [], []
    for k, (P, L) in enumerate(g.blocks()):
        for i in g.bits(P):
            for j in g.bits(L):
                r.append(k); c.append(i * 30 + j)
    return sp.csr_matrix((np.ones(len(r), dtype=np.int64), (r, c)), shape=(len(g.blocks()), 750))


class Problem:
    def __init__(self, d):
        self.d = d
        self.name = d.get('name', '?')
        self.cap = int(d['cap'])
        self.cells = [int(x) for x in d['cells']]
        assert all(okcell(x) for x in self.cells), 'variable cell not ok'
        self.n = len(self.cells)
        self.pos = {x: k for k, x in enumerate(self.cells)}
        ub = d.get('ub')
        self.ub = np.full(self.n, ub if ub is not None else self.cap, dtype=np.int64)
        self.lb = np.zeros(self.n, dtype=np.int64)
        for x in d.get('one', []):
            self.lb[self.pos[int(x)]] = 1
        self.zero = [int(x) for x in d.get('zero', [])]
        assert not set(self.zero) & set(self.cells)
        self.ids = [c['id'] for c in d['cases']]
        self.obj = np.zeros((len(self.ids), self.n), dtype=np.int64)
        for k, c in enumerate(d['cases']):
            for x, v in c['obj'].items():
                if int(x) in self.pos:
                    self.obj[k, self.pos[int(x)]] = int(v)
        self.rhs = np.array([int(c['rhs']) for c in d['cases']], dtype=np.int64)
        self.lpdata = d.get('lp', {})
        full = inc750()
        B = full[:, self.cells].tocsr()
        self.keep = np.nonzero(np.diff(B.indptr) > 0)[0]
        self.B = B[self.keep].tocsr()
        self.Bc = self.B.tocsc()
        # a block's load is fixed by lb only if all its cells are variable; constant part from forced cells = 0
        self.act = []          # shared warm-start active set (block indices into self.B)

    @classmethod
    def from_arrays(cls, B, objs, rhs, cap, ub=None, lb=None, name='arrays'):
        """pipeline entry: B = CSR (blocks × n) over the caller's variable cells (any row set that contains every
        maximal block restricted to those cells), objs = K × n integer case vectors, rhs = K integers."""
        P = cls.__new__(cls)
        P.d = {}; P.name = name; P.cap = int(cap)
        objs = np.asarray(objs)
        P.n = objs.shape[1]; P.cells = list(range(P.n)); P.pos = {k: k for k in range(P.n)}
        P.ub = np.full(P.n, P.cap if ub is None else int(ub), dtype=np.int64) if np.ndim(ub) == 0 \
            else np.asarray(ub, dtype=np.int64)
        P.lb = np.zeros(P.n, dtype=np.int64) if lb is None else np.asarray(lb, dtype=np.int64)
        P.zero = []
        P.ids = [str(k) for k in range(objs.shape[0])]
        P.obj = np.rint(objs).astype(np.int64)
        assert (P.obj == objs).all(), 'case vectors must be integer'
        P.rhs = np.broadcast_to(np.asarray(rhs, dtype=np.int64), (objs.shape[0],)).copy()
        P.lpdata = {}
        B = sp.csr_matrix(B).astype(np.int64)
        P.keep = np.nonzero(np.diff(B.indptr) > 0)[0]
        P.B = B[P.keep].tocsr(); P.Bc = P.B.tocsc(); P.act = []
        return P

    # ------------------------------------------------------------- exact integer check
    def margins(self, w, idx=None):
        idx = range(len(self.ids)) if idx is None else idx
        return np.array([int(self.obj[c] @ w) - int(self.rhs[c]) for c in idx], dtype=np.int64)

    def feasible(self, w):
        w = np.asarray(w, dtype=np.int64)
        return bool((w >= self.lb).all() and (w <= self.ub).all() and int((self.B @ w).max()) <= self.cap)

    def table(self, w):
        return {f'{x // 30},{x % 30}': int(w[k]) for k, x in enumerate(self.cells) if w[k] > 0}

    def vec(self, W):
        w = np.zeros(self.n, dtype=np.int64)
        for key, v in W.items():
            i, j = map(int, key.split(','))
            w[self.pos[i * 30 + j]] = int(v)
        return w

    # ------------------------------------------------------------- LP (max-min margin)
    def lp(self, idx, cap=None, rhs=None, tau=None, l1=False):
        """max t s.t. obj_c·w − rhs_c ≥ t (c ∈ idx), B w ≤ cap, lb ≤ w ≤ ub.
        l1=True: max Σ_c u_c, u_c ≤ 0, u_c ≤ obj_c·w − rhs_c − tau (max feasible subsystem heuristic).
        Returns (t, w real, value)."""
        from scipy.optimize import linprog
        cap = self.cap if cap is None else cap
        rhs = self.rhs if rhs is None else rhs
        idx = list(idx)
        O = self.obj[idx].astype(float)
        R = rhs[idx].astype(float)
        n, K = self.n, len(idx)
        ubs = np.minimum(self.ub, cap) if cap != self.cap else self.ub
        if not self.act:
            pos = np.maximum(O.min(0), 0) + 1e-3 * np.maximum(O.max(0), 0)
            self.act = list(np.argsort(-(self.B @ pos), kind='stable')[:1500])
        act = list(self.act)
        if l1:
            nv = n + K
            c = np.zeros(nv); c[n:] = -1
            Acase = sp.hstack([sp.csr_matrix(-O), sp.identity(K, format='csr')])
            bcase = -R - (tau or 0)
            bounds = [(lo, hi) for lo, hi in zip(self.lb, ubs)] + [(None, 0)] * K
        else:
            nv = n + 1
            c = np.zeros(nv); c[-1] = -1
            Acase = sp.hstack([sp.csr_matrix(-O), sp.csr_matrix(np.ones((K, 1)))])
            bcase = -R
            bounds = [(lo, hi) for lo, hi in zip(self.lb, ubs)] + [(None, None)]
        for it in range(300):
            Ab = sp.hstack([self.B[act], sp.csr_matrix((len(act), nv - n))])
            A = sp.vstack([Acase, Ab]).tocsr()
            b = np.concatenate([bcase, np.full(len(act), float(cap))])
            res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs')
            if res.status != 0:
                res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method='highs-ipm')
            if res.status != 0:
                raise RuntimeError(f'LP status {res.status}: {res.message}')
            w = res.x[:n]
            load = self.B @ w
            viol = np.nonzero(load > cap + 1e-7)[0]
            if len(viol) == 0:
                tight = np.nonzero(load > cap - 1e-6)[0]
                self.act = sorted(set(self.act) | set(tight.tolist()))
                t = float((O @ w - R).min())
                return t, w, -res.fun
            act += viol[np.argsort(-load[viol], kind='stable')][:2000].tolist()
        raise RuntimeError('LP cutting planes did not converge')

    # ------------------------------------------------------------- old path: floor + greedy +1 repair
    def floor_repair(self, idx, y, cap=None, rhs=None, repair=True):
        cap = self.cap if cap is None else cap
        rhs = self.rhs if rhs is None else rhs
        idx = list(idx)
        w = np.clip(np.floor(y + 1e-7).astype(np.int64), self.lb, self.ub)
        load = self.B @ w
        while load.max() > cap:                       # only possible when lb forced a cell up
            b = int(np.argmax(load)); cl = self.B[b].nonzero()[1]
            t = max((k for k in cl if w[k] > self.lb[k]), key=lambda k: w[k]); w[t] -= 1; load = self.B @ w
        if not repair:
            return w
        return self.greedy(idx, w, cap, rhs, unit=True)

    def greedy(self, idx, w, cap=None, rhs=None, unit=False, y=None):
        """raise the tightest case's best coordinates while every block stays ≤ cap (and w ≤ ub)."""
        cap = self.cap if cap is None else cap
        rhs = self.rhs if rhs is None else rhs
        idx = list(idx)
        O = self.obj[idx]
        w = w.copy()
        load = self.B @ w
        sc = O.min(0)
        for it in range(200000):
            mg = O @ w - rhs[idx]
            c = int(mg.argmin())
            if mg[c] >= 0 and unit:
                break
            # candidates: positive coefficient for the worst case, best for the group as tie-break
            key = O[c] + 0.01 * sc
            done = False
            for k in np.argsort(-key, kind='stable')[:3000]:
                if O[c, k] <= 0:
                    break
                if w[k] >= self.ub[k]:
                    continue
                rr = self.Bc[:, k].indices
                sl = cap - (load[rr].max() if len(rr) else 0)
                if sl <= 0:
                    continue
                d = 1 if unit else int(min(sl, self.ub[k] - w[k]))
                w[k] += d; load[rr] += d; done = True
                break
            if not done:
                break
        return w

    # ------------------------------------------------------------- MILP max-margin rounding
    def milp(self, idx, y, cap=None, rhs=None, radius=2, time_limit=60, t_hint=None, verbose=False, gap=0.0):
        """max t over integer w in the box [floor(y)-r, ceil(y)+r] ∩ [lb, ub] (r = None: the whole range).
        Block rows: every block whose maximal load inside the box exceeds cap (exact: no other block can be
        violated by a box point). Returns (w int or None, t, info)."""
        from scipy.optimize import milp, LinearConstraint, Bounds
        cap = self.cap if cap is None else cap
        rhs = self.rhs if rhs is None else rhs
        idx = list(idx)
        O = self.obj[idx]
        R = rhs[idx]
        n = self.n
        ubs = np.minimum(self.ub, cap)
        if radius is None:
            lo, hi = self.lb.copy(), ubs.copy()
        else:
            lo = np.maximum(self.lb, np.floor(y + 1e-7).astype(np.int64) - radius)
            hi = np.minimum(ubs, np.ceil(y - 1e-7).astype(np.int64) + radius)
            lo = np.minimum(lo, hi)
        # cells with no positive coefficient in the group only cost load: fix them at their lower bound
        dead = O.max(0) <= 0
        hi = np.where(dead, self.lb, hi); lo = np.where(dead, self.lb, lo)
        bmax = self.B @ hi
        rows = np.nonzero(bmax > cap)[0]
        info = {'box_rows': int(len(rows)), 'free': int((hi > lo).sum())}
        # rows that are implied by another (same cell set restricted to free cells) are kept: HiGHS presolve
        t_ub = float((O @ np.maximum(y, 0) - R).min()) if t_hint is None else t_hint
        c = np.zeros(n + 1); c[-1] = -1
        A_case = sp.hstack([sp.csr_matrix(-O.astype(float)), sp.csr_matrix(np.ones((len(idx), 1)))])
        A_blk = sp.hstack([self.B[rows].astype(float), sp.csr_matrix((len(rows), 1))])
        A = sp.vstack([A_case, A_blk]).tocsr()
        lb_c = np.concatenate([np.full(len(idx), -np.inf), np.full(len(rows), -np.inf)])
        ub_c = np.concatenate([-R.astype(float), np.full(len(rows), float(cap))])
        integ = np.concatenate([np.ones(n), [0]])
        bnds = Bounds(np.concatenate([lo, [-1e9]]).astype(float), np.concatenate([hi, [np.floor(t_ub) + 1]]).astype(float))
        t0 = time.time()
        res = milp(c, integrality=integ, bounds=bnds, constraints=LinearConstraint(A, lb_c, ub_c),
                   options={'time_limit': time_limit, 'disp': verbose, 'mip_rel_gap': gap})
        info['secs'] = round(time.time() - t0, 1)
        info['status'] = int(res.status)
        if res.x is None:
            return None, None, info
        w = np.round(res.x[:n]).astype(np.int64)
        info['bound'] = float(-res.mip_dual_bound) if getattr(res, 'mip_dual_bound', None) is not None else None
        if not ((w >= self.lb).all() and (w <= self.ub).all() and int((self.B @ w).max()) <= cap):
            info['error'] = 'MILP point fails the exact check'
            return None, None, info
        return w, int((O @ w - R).min()), info

    def round_group(self, idx, y=None, t_lp=None, cap=None, rhs=None, radius=2, time_limit=60, log=print):
        """best integer table for the group: MILP (box radius r, then r+2 if the box bound is binding), greedy
        fallback. Returns dict(w, t, method, lp, floor, info)."""
        idx = list(idx)
        if y is None:
            t_lp, y, _ = self.lp(idx, cap, rhs)
        wf = self.floor_repair(idx, y, cap, rhs)
        tf = int(self.margins_c(wf, idx, rhs).min())
        best = (tf, wf, 'floor')
        wg = self.greedy(idx, self.floor_repair(idx, y, cap, rhs, repair=False), cap, rhs, unit=False)
        tg = int(self.margins_c(wg, idx, rhs).min())
        if tg > best[0]:
            best = (tg, wg, 'greedy')
        infos = []
        for r in ([radius] if radius is not None else [None]):
            w, t, info = self.milp(idx, y, cap, rhs, radius=r, time_limit=time_limit)
            info['radius'] = r; infos.append(info)
            if w is not None and t > best[0]:
                best = (t, w, f'milp(r={r})')
        return {'w': best[1], 't': best[0], 'method': best[2], 'lp': t_lp, 'floor': tf, 'greedy': tg,
                'milp': infos}

    def margins_c(self, w, idx, rhs=None):
        rhs = self.rhs if rhs is None else rhs
        return self.obj[list(idx)] @ w - rhs[list(idx)]


def round_table(B, objs, rhs, cap, y, ub=None, lb=None, time_limit=60, radius=2, t_lp=None):
    """drop-in for the pipelines' floor + repair: (w int, min margin obj·w − rhs, max block load).
    Best of floor+unit repair (old path), floor+greedy, and the max-margin MILP around the LP point y."""
    P = Problem.from_arrays(B, objs, rhs, cap, ub, lb)
    r = P.round_group(range(len(P.ids)), np.asarray(y, dtype=float), t_lp, radius=radius, time_limit=time_limit)
    w = r['w']
    assert P.feasible(w)
    return w, int(r['t']), int((P.B @ w).max()), r


def load_problem(path):
    return Problem(json.load(open(path)))


# ----------------------------------------------------------------- worker helpers (fork pool)
_P = None


def _init(path):
    global _P
    _P = load_problem(path)


def _per_case(args):
    k, radius, tl = args
    t0 = time.time()
    cid = _P.ids[k]
    y = None
    if cid in _P.lpdata:
        y = np.zeros(_P.n)
        for key, v in _P.lpdata[cid]['w'].items():
            if int(key) in _P.pos:
                y[_P.pos[int(key)]] = v
        t_lp = float(_P.lpdata[cid]['t'])
    else:
        t_lp, y, _ = _P.lp([k])
    r = _P.round_group([k], y, t_lp, radius=radius, time_limit=tl)
    r['secs'] = round(time.time() - t0, 1)
    r['k'] = k
    r['y'] = y
    return r


def _group(args):
    idx, radius, tl = args
    t0 = time.time()
    t_lp, y, _ = _P.lp(idx)
    r = _P.round_group(idx, y, t_lp, radius=radius, time_limit=tl)
    r['secs'] = round(time.time() - t0, 1)
    r['idx'] = list(idx)
    return r


def pool(path, jobs):
    import multiprocessing as mp
    return mp.get_context('fork').Pool(jobs, initializer=_init, initargs=(path,))


# ----------------------------------------------------------------- multi-case cover
def grow(P, seed, cand, tau, log, maxrej=4, maxlp=40):
    """greedy max-min LP growth: start from seed, add every candidate the current LP point already serves with
    margin ≥ tau (free), then try the best remaining candidate (keep it if the group LP margin stays ≥ tau);
    stop after maxrej consecutive rejections or maxlp LPs. Returns (group, LP margin, y)."""
    g = list(seed)
    t, y, _ = P.lp(g)
    rej = set(); nrej = 0; nlp = 1
    while nlp < maxlp:
        rest = [c for c in cand if c not in g and c not in rej]
        if not rest:
            break
        m = P.obj[rest] @ y - P.rhs[rest]
        free = [c for c, v in zip(rest, m) if v >= tau - 1e-6]
        if free:
            g += free
            continue
        c = rest[int(np.argmax(m))]
        t2, y2, _ = P.lp(g + [c]); nlp += 1
        if t2 >= tau:
            g.append(c); t, y = t2, y2; nrej = 0
        else:
            rej.add(c); nrej += 1
            if nrej >= maxrej:
                break
    return g, t, y


def cover(P, path, jobs=5, radius=2, tl=60, tau=15, log=print, per=None, maxtry=6, hints=None, subset=None):
    """tables serving all cases with few tables. hints = list of case-index groups to try whole first
    (e.g. one per (p, l) block); per = per-case results (dicts with 'w') added to the final set-cover pool."""
    left = list(range(len(P.ids))) if subset is None else list(subset)
    tables = []
    t0 = time.time()
    hints = [list(h) for h in (hints or [])]
    while left:
        grp = None
        for h in hints:
            hl = [c for c in h if c in left]
            if not hl:
                continue
            t, y, _ = P.lp(hl)
            log(f'  cover: hint group of {len(hl)}: LP margin {t:.1f} {round(time.time() - t0)}s')
            if t >= tau:
                grp, yg, t_lp = hl, y, t
            else:
                # grow inside the hint group from its hardest case under the group LP point
                m = P.obj[hl] @ y - P.rhs[hl]
                seed = [hl[int(np.argmin(m))]]
                grp, t_lp, yg = grow(P, seed, hl, tau, log)
            break
        if grp is None:
            seed = [left[0]]
            grp, t_lp, yg = grow(P, seed, left, tau, log)
        ok = None
        for attempt in range(maxtry):
            r = P.round_group(grp, yg, t_lp, radius=radius, time_limit=tl)
            log(f'  cover: group of {len(grp)} (left {len(left)}): LP margin {t_lp:.1f}, integer {r["t"]} '
                f'[{r["method"]}; floor {r["floor"]}] {round(time.time() - t0)}s')
            if r['t'] >= 0:
                ok = r; break
            if len(grp) == 1:
                break
            m2 = P.obj[grp] @ yg - P.rhs[grp]
            drop = grp[int(np.argmin(m2))]
            grp = [c for c in grp if c != drop]
            t_lp, yg, _ = P.lp(grp)
        if ok is None:
            log('  cover: no integer table for case ' + P.ids[grp[0]])
            return None
        w = ok['w']
        served = [c for c in left if int(P.obj[c] @ w) >= int(P.rhs[c])]
        tables.append(w)
        log(f'  cover: table {len(tables) - 1} serves {len(served)} remaining cases')
        left = [c for c in left if c not in served]
    allw = list(tables) + ([r['w'] for r in per] if per else [])
    serve = [set(c for c in range(len(P.ids)) if int(P.obj[c] @ w) >= int(P.rhs[c])) for w in allw]
    U = set(range(len(P.ids)) if subset is None else subset); pick = []
    while U:
        b = max(range(len(allw)), key=lambda t: (len(serve[t] & U), -t))
        pick.append(b); U -= serve[b]
    return [allw[b] for b in pick]


def reduce_k(P, groups, tables, tau=15, radius=2, tl=60, log=print, maxlp=60):
    """K − 1 steps: dissolve the smallest group by moving each of its cases into another group whose max-min LP
    stays ≥ tau, then re-round the changed groups (MILP); commit only if every changed group's integer margin
    is ≥ 0. Repeats while it succeeds. groups: list of case-index lists, tables: matching integer vectors."""
    t0 = time.time()
    groups = [list(g) for g in groups]; tables = list(tables)
    lpv = [P.lp(g)[0] for g in groups]
    nlp = len(groups)
    failed = set()
    while len(groups) > 1 and nlp < maxlp:
        order = sorted((i for i in range(len(groups)) if i not in failed), key=lambda i: len(groups[i]))
        if not order:
            break
        s = order[0]
        new = {i: list(groups[i]) for i in range(len(groups)) if i != s}
        newt = {}
        ok = True
        S = sorted(groups[s], key=lambda c: int(P.obj[c] @ tables[s]) - int(P.rhs[c]))
        for c in S:
            placed = False
            hc = hint_of(P, c)
            for i in sorted(new, key=lambda i: -(newt.get(i, lpv[i]))):
                if hc is not None and not any(hint_of(P, x) == hc for x in new[i]):
                    continue                       # hints (e.g. the (p, l) line) limit the targets
                # cheap pre-test: the case's margin under the target's current table
                t, y, _ = P.lp(new[i] + [c]); nlp += 1
                if t >= tau:
                    new[i].append(c); newt[i] = t; placed = True; break
                if nlp >= maxlp:
                    break
            if not placed:
                ok = False; break
        if not ok:
            log(f'  reduce: group {s} ({len(groups[s])} cases) cannot be dissolved; {round(time.time() - t0)}s')
            failed.add(s); continue
        trial = {}
        for i in newt:
            r = P.round_group(new[i], None, None, radius=radius, time_limit=tl)
            trial[i] = r
            log(f'  reduce: group {i} + moved cases: {len(new[i])} cases, LP {r["lp"]:.1f}, integer {r["t"]}')
            if r['t'] < 0:
                ok = False; break
        if not ok:
            failed.add(s); continue
        for i, r in trial.items():
            groups[i] = new[i]; tables[i] = r['w']; lpv[i] = r['lp']
        keep = [i for i in range(len(groups)) if i != s]
        groups = [groups[i] for i in keep]; tables = [tables[i] for i in keep]; lpv = [lpv[i] for i in keep]
        failed = set()
        log(f'  reduce: K -> {len(groups)} ({round(time.time() - t0)}s)')
    return groups, tables


def hint_of(P, c):
    cs = P.d.get('cases', [])
    return cs[c].get('hint') if c < len(cs) else None


def hints(P):
    """case groups from the problem file's optional per-case "hint" field (e.g. the (p, l) block)."""
    h = {}
    for k, c in enumerate(P.d.get('cases', [])):
        if 'hint' in c:
            h.setdefault(str(c['hint']), []).append(k)
    return list(h.values())


def assign_best(P, tables, idx=None):
    """each case (of idx) -> the table with the largest margin."""
    out = {}
    for c in (range(len(P.ids)) if idx is None else idx):
        m = [int(P.obj[c] @ w) - int(P.rhs[c]) for w in tables]
        k = int(np.argmax(m))
        out[P.ids[c]] = (k, m[k])
    return out


def write_out(P, outdir, tables, extra, idx=None):
    os.makedirs(outdir + '/tables', exist_ok=True)
    for k, w in enumerate(tables):
        assert P.feasible(w)
        json.dump(P.table(w), open(f'{outdir}/tables/{k}.json', 'w'), sort_keys=True)
    asg = assign_best(P, tables, idx)
    json.dump({c: k for c, (k, m) in asg.items()}, open(outdir + '/assign.json', 'w'), indent=0)
    extra['K'] = len(tables)
    extra['closes'] = all(m >= 0 for k, m in asg.values())
    extra['margin'] = {c: m for c, (k, m) in asg.items()}
    json.dump(extra, open(outdir + '/report.json', 'w'), indent=1, default=lambda o: o.tolist())
    open(outdir + '/wlist.txt', 'w').write(''.join(f'{os.path.abspath(outdir)}/tables/{k}.json\n'
                                                     for k in range(len(tables))))
    return asg


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('prob')
    ap.add_argument('--out', required=True)
    ap.add_argument('--mode', default='per', choices=['per', 'cover', 'group', 'reduce', 'merge'])
    ap.add_argument('--group', help='case ids (comma) for --mode group; default all cases')
    ap.add_argument('--jobs', type=int, default=5)
    ap.add_argument('--time', type=float, default=60, help='MILP time limit per table (s)')
    ap.add_argument('--radius', type=int, default=2, help='MILP box radius around the LP point (-1: no box)')
    ap.add_argument('--tau', type=float, default=15, help='cover: LP margin reserve for the integer rounding')
    ap.add_argument('--src', help='reduce: a previous cover output DIR')
    ap.add_argument('--with-per', action='store_true', help='cover: also run per-case tables first (set-cover pool)')
    ap.add_argument('--scales', default='1', help='homogeneous scale search (real-weight families only)')
    a = ap.parse_args()
    radius = None if a.radius < 0 else a.radius
    T0 = time.time()
    P = load_problem(a.prob)
    log = lambda *x: print(*x, flush=True)
    log(f'{P.name}: {len(P.ids)} cases, {P.n} variable cells, {P.B.shape[0]} blocks, cap {P.cap}')
    rep = {'name': P.name, 'mode': a.mode, 'args': vars(a)}
    idx = None
    if a.mode == 'group':
        idx = list(range(len(P.ids))) if not a.group else [P.ids.index(x) for x in a.group.split(',')]
        best = None
        for s in [float(x) for x in a.scales.split(',')]:
            cap = int(np.floor(P.cap * s)); rhs = np.ceil(P.rhs * s).astype(np.int64)
            t_lp, y, _ = P.lp(idx, cap, rhs)
            r = P.round_group(idx, y, t_lp, cap, rhs, radius=radius, time_limit=a.time)
            log(f'scale {s}: LP margin {t_lp:.2f}, floor {r["floor"]}, greedy {r["greedy"]}, '
                f'best {r["t"]} [{r["method"]}] milp {r["milp"]}')
            if best is None or r['t'] >= 0:
                best = (s, r)
            if r['t'] >= 0:
                break
        s, r = best
        if s != 1:
            log('note: scale ≠ 1 changes CAP / rhs: the statement must allow it (real weights)')
            P.cap = int(np.floor(P.cap * s)); P.rhs = np.ceil(P.rhs * s).astype(np.int64)
        rep.update({'lp': r['lp'], 'floor': r['floor'], 'greedy': r['greedy'], 'best': r['t'],
                    'method': r['method'], 'milp': r['milp'], 'scale': s})
        tables = [r['w']]
    elif a.mode == 'merge':
        tables = []
        for d in a.src.split(','):
            k = 0
            while os.path.exists(f'{d}/tables/{k}.json'):
                tables.append(P.vec(json.load(open(f'{d}/tables/{k}.json')))); k += 1
        log(f'merge: {len(tables)} tables from {a.src}')
    elif a.mode == 'reduce':
        tabs = []
        while os.path.exists(f'{a.src}/tables/{len(tabs)}.json'):
            tabs.append(P.vec(json.load(open(f'{a.src}/tables/{len(tabs)}.json'))))
        asg = assign_best(P, tabs)
        groups = [[c for c in range(len(P.ids)) if asg[P.ids[c]][0] == k] for k in range(len(tabs))]
        log(f'reduce from {a.src}: K = {len(tabs)}, groups {[len(g) for g in groups]}')
        groups, tables = reduce_k(P, groups, tabs, a.tau, radius, a.time, log)
    elif a.mode == 'cover' and not a.with_per:
        sub = None
        if a.group:
            sub = [P.ids.index(x) for x in a.group.split(',')]; idx = sub
        tables = cover(P, a.prob, a.jobs, radius, a.time, a.tau, log, hints=hints(P), subset=sub)
        if tables is None:
            sys.exit(4)
    else:
        with pool(a.prob, a.jobs) as pl:
            per = sorted(pl.map(_per_case, [(k, radius, a.time) for k in range(len(P.ids))]), key=lambda r: r['k'])
        rows = []
        for r in per:
            rows.append({'id': P.ids[r['k']], 'lp': r['lp'], 'floor': r['floor'], 'greedy': r['greedy'],
                         'best': r['t'], 'method': r['method'], 'secs': r['secs'],
                         'milp': r['milp']})
            log(f"  {P.ids[r['k']]}: LP {r['lp']:.1f} floor {r['floor']} greedy {r['greedy']} -> {r['t']} "
                f"[{r['method']}] {r['secs']}s")
        rep['per_case'] = rows
        if a.mode == 'per':
            tables = [r['w'] for r in per]
        else:
            tables = cover(P, a.prob, a.jobs, radius, a.time, a.tau, log, per=per, hints=hints(P))
            if tables is None:
                sys.exit(4)
    rep['secs'] = round(time.time() - T0, 1)
    asg = write_out(P, a.out, tables, rep, idx)
    mn = min(m for k, m in asg.values())
    log(f'K = {len(tables)}, min margin {mn}, all close: {mn >= 0}; {rep["secs"]} s -> {a.out}')
    sys.exit(0 if mn >= 0 else 1)


if __name__ == '__main__':
    main()

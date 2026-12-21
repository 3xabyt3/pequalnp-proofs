# tool: generic branch-and-price over an ENUMERATED column set (e.g. all maximal blocks of a cover model): a highspy simplex
#       master kept warm across nodes, full pricing (rc = c - A^T y over every column, vectorised), global cut rows,
#       branching rules var / pair (Ryan-Foster style for covers) / group-sum (driver-defined column groups), Lagrangian
#       node bound (valid before convergence when a cap kappa on sum x is known), best-first tree with checkpoint/resume,
#       Knuth random-dive tree-size estimator.
# in: import it: Problem(c, A, rlo, rhi, lo0, hi0, kappa, target, int_obj) + BnP(problem, ...). See README.md.
# out: per-node JSON lines (nodes.jsonl), tree state (state.json + pool.npy + cuts.npz), history lines (hist.jsonl).
# by: linux 2026-12-21 (bnp_c89c subagent, owner-approved job (d)); master code grown from work/scratch/linux/f1_c89c/f1_cg.py
import os, sys, json, time, heapq, math
import numpy as np, scipy.sparse as sp
sys.path.insert(0, '_pylib_highs')
import highspy

INF = highspy.kHighsInf
BIG = 1000.0


class Problem:
    """min c.x  s.t. rlo <= A x <= rhi, lo0 <= x <= hi0, x integer; columns are enumerated (A has all of them).
    kappa: a valid upper bound on sum(x) for every integer solution (used in the Lagrangian bound), or None.
    target: prune a node when its bound shows obj >= target (int_obj: bound > target - 1 + tol)."""

    def __init__(self, c, A, rlo, rhi, lo0, hi0, kappa=None, target=None, int_obj=True, groups=None, prefer=None):
        self.c = np.asarray(c, float); self.A = sp.csc_matrix(A); self.n = len(self.c); self.m = self.A.shape[0]
        self.AT = self.A.T.tocsr()
        self.rlo = np.asarray(rlo, float); self.rhi = np.asarray(rhi, float)
        self.lo0 = np.asarray(lo0, float); self.hi0 = np.asarray(hi0, float)
        self.kappa = kappa; self.target = target; self.int_obj = int_obj
        self.groups = groups or {}          # name -> int array of column indices (for 'group' branching rows)
        self.prefer = prefer                # bool mask: columns preferred by 'var' branching (None = all)

    def prune_value(self):
        if self.target is None: return INF
        return self.target - 1 + 1e-6 if self.int_obj else self.target - 1e-9


class BnP:
    def __init__(self, P, log=print, add_per_round=1500, seed_cols=None, tl_node=600.0):
        self.P = P; self.log = log; self.add_per_round = add_per_round; self.tl_node = tl_node
        n, m = P.n, P.m
        H = highspy.Highs(); H.setOptionValue('output_flag', False); H.setOptionValue('threads', 1)
        H.setOptionValue('solver', 'simplex')
        lp = highspy.HighsLp(); lp.num_row_ = m; lp.num_col_ = 0; lp.row_lower_ = P.rlo; lp.row_upper_ = P.rhi
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise; lp.a_matrix_.start_ = np.zeros(1, np.int32)
        H.passModel(lp); self.H = H
        self.nart = 0; self._add_art(np.arange(m), P.rlo, P.rhi)
        # extra rows (cuts: global; branch rows: per node). each: dict(key, idx, val, lo, hi)
        self.cuts = []; self.brows = []           # rows currently in master, in master order after base rows
        self._rebuild_X(cuts_changed=True)       # extra rows for pricing: Xcut (cuts) + Xb (branch rows)
        self.mpos = np.full(n, -1, np.int64)      # master column position of model column (or -1)
        self.mcol = [-1] * self.nart              # model column of master position (artificials: -1)
        self.brow_art = []                        # master positions of the artificials of the current branch rows
        self.lo = P.lo0.copy(); self.hi = P.hi0.copy(); self.excl = np.zeros(n, bool)
        if seed_cols is not None: self.add_cols(seed_cols)

    # ---------------------------------------------------------------- master structure
    def _add_art(self, rows, lo, hi):
        """artificial columns (cost BIG): +e_r for a finite lower side, -e_r for a finite upper side"""
        idx, val = [], []
        for r, l, h in zip(rows, lo, hi):
            if l > -INF: idx.append(int(r)); val.append(1.0)
            if h < INF: idx.append(int(r)); val.append(-1.0)
        k = len(idx)
        if not k: return
        self.H.addCols(k, np.full(k, BIG), np.zeros(k), np.full(k, INF), k, np.arange(k, dtype=np.int32),
                       np.array(idx, np.int32), np.array(val))
        self.nart += k
        if hasattr(self, 'mcol'): self.mcol.extend([-1] * k)
        return k

    def _colmat(self, cols):
        """coefficients of model columns over the current master rows (base + extra rows)"""
        parts = [self.P.A[:, cols]]
        if self.Xcut.shape[0]: parts.append(self.Xcut_c[:, cols])
        if self.Xb.shape[0]: parts.append(self.Xb.tocsc()[:, cols])
        return sp.csc_matrix(sp.vstack(parts).tocsc()) if len(parts) > 1 else sp.csc_matrix(parts[0])

    def add_cols(self, cols):
        cols = np.unique(np.asarray(cols, np.int64)); cols = cols[self.mpos[cols] < 0]
        if not len(cols): return 0
        sub = self._colmat(cols)
        lo = self.lo[cols]; hi = np.where(self.excl[cols], 0.0, self.hi[cols])
        self.H.addCols(len(cols), self.P.c[cols], lo, hi, sub.nnz, sub.indptr[:-1].astype(np.int32),
                       sub.indices.astype(np.int32), sub.data.astype(float))
        base = self.H.getNumCol() - len(cols)
        self.mpos[cols] = base + np.arange(len(cols)); self.mcol.extend(cols.tolist())
        return len(cols)

    @staticmethod
    def _stack(rows, n):
        if not rows: return sp.csr_matrix((0, n))
        ip = [0]; ii = []; vv = []
        for r in rows: ii.append(r['idx']); vv.append(r['val']); ip.append(ip[-1] + len(r['idx']))
        return sp.csr_matrix((np.concatenate(vv), np.concatenate(ii), np.array(ip)), shape=(len(rows), n))

    def _rebuild_X(self, cuts_changed=False):
        """cut rows (static, CSR + CSC copy) and branch rows (small) kept apart, so a node switch never copies the cuts"""
        if cuts_changed or not hasattr(self, 'Xcut'):
            self.Xcut = self._stack(self.cuts, self.P.n); self.Xcut_c = self.Xcut.tocsc()
        self.Xb = self._stack(self.brows, self.P.n)
        self.X = self.Xcut   # kept for compatibility (shape check only)
        self.nextra = len(self.cuts) + len(self.brows)

    def _push_rows(self, rows):
        """append rows to the master (coefficients over the columns already in the master); returns artificial positions"""
        if not rows: return []
        pool = np.array([k for k in self.mcol if k >= 0], np.int64)
        st, ix, vl = [], [], []; nz = 0
        for r in rows:
            v = np.zeros(self.P.n); v[r['idx']] = r['val']
            pv = v[pool]; nzp = np.flatnonzero(pv)
            st.append(nz); ix.append(self.mpos[pool[nzp]].astype(np.int32)); vl.append(pv[nzp]); nz += len(nzp)
        lo = np.array([r['lo'] for r in rows]); hi = np.array([r['hi'] for r in rows])
        r0 = self.H.getNumRow()
        self.H.addRows(len(rows), lo, hi, nz, np.array(st, np.int32),
                       np.concatenate(ix) if nz else np.zeros(0, np.int32), np.concatenate(vl) if nz else np.zeros(0))
        c0 = self.H.getNumCol()
        k = self._add_art(np.arange(r0, r0 + len(rows)), lo, hi)
        return list(range(c0, c0 + k))

    def add_cuts(self, rows):
        for r in rows: r['idx'] = np.asarray(r['idx'], np.int64); r['val'] = np.asarray(r['val'], float)
        # cuts go before branch rows: drop branch rows, add cuts, re-add branch rows
        br = self.brows; self._drop_brows(0)
        self._push_rows(rows); self.cuts.extend(rows); self._rebuild_X(cuts_changed=True)
        self.brow_art = self._push_rows(br); self.brows = br; self._rebuild_X()

    def _drop_brows(self, keep):
        """delete branch rows keep.. (and every branch-row artificial; the kept rows get fresh ones)"""
        if len(self.brows) <= keep and not self.brow_art: return
        m0 = self.P.m + len(self.cuts)
        k = len(self.brows) - keep
        if k > 0: self.H.deleteRows(k, np.arange(m0 + keep, m0 + keep + k, dtype=np.int32))
        if self.brow_art:
            self.H.deleteCols(len(self.brow_art), np.array(self.brow_art, np.int32))
            ds = set(self.brow_art); self.mcol = [c for p, c in enumerate(self.mcol) if p not in ds]
            self.nart -= len(self.brow_art); self.brow_art = []
            self.mpos[:] = -1; mc = np.array(self.mcol, np.int64); p = np.flatnonzero(mc >= 0); self.mpos[mc[p]] = p
        kept = self.brows[:keep]; self.brows = kept; self._rebuild_X()
        if kept:
            lo = np.array([r['lo'] for r in kept]); hi = np.array([r['hi'] for r in kept])
            c0 = self.H.getNumCol(); kk = self._add_art(np.arange(m0, m0 + keep), lo, hi); self.brow_art = list(range(c0, c0 + kk))

    # ---------------------------------------------------------------- node constraints
    def _support(self, con):
        P = self.P
        if con['t'] == 'pair':   # columns covering both rows r1, r2 of the base matrix
            return self._pair_support(*con['r'])
        if con['t'] == 'group':
            return np.asarray(P.groups[con['g']], np.int64)
        raise ValueError(con)

    def _pair_support(self, r1, r2):
        A = self.P.A
        # rows of a CSC matrix: use the transpose (CSR of A^T has row = column); build a cached CSR of A
        if not hasattr(self, '_Ar'): self._Ar = self.P.A.tocsr()
        s1 = self._Ar.indices[self._Ar.indptr[r1]:self._Ar.indptr[r1 + 1]]
        s2 = self._Ar.indices[self._Ar.indptr[r2]:self._Ar.indptr[r2 + 1]]
        return np.intersect1d(s1, s2).astype(np.int64)

    def set_node(self, cons):
        """cons: list of {'t':'lb'|'ub','k',v} | {'t':'apart','r':[r1,r2]} | {'t':'pair'|'group',...,'lo','hi'} (row)"""
        P = self.P
        lo = P.lo0.copy(); hi = P.hi0.copy(); excl = np.zeros(P.n, bool); rows = []
        for cn in cons:
            t = cn['t']
            if t == 'lb': lo[cn['k']] = max(lo[cn['k']], cn['v'])
            elif t == 'ub': hi[cn['k']] = min(hi[cn['k']], cn['v'])
            elif t == 'apart': excl[self._pair_support(*cn['r'])] = True
            else:
                idx = self._support(cn)
                rows.append(dict(key=json.dumps(cn, sort_keys=True), idx=idx, val=np.ones(len(idx)),
                                 lo=cn.get('lo', -INF), hi=cn.get('hi', INF)))
        excl |= hi <= 0
        if np.any(lo[excl] > 0): return False          # contradictory node
        self.lo, self.hi, self.excl = lo, hi, excl
        need = np.flatnonzero(lo > 0); self.add_cols(need)
        # rows: keep identical ones (cheap path: rebuild if keys differ)
        old = [r['key'] for r in self.brows]; new = [r['key'] for r in rows]
        if old != new:
            pre = 0
            while pre < min(len(old), len(new)) and old[pre] == new[pre]: pre += 1
            self._drop_brows(pre)
            add = rows[pre:]
            if add:
                self._rebuild_X()
                self.brow_art += self._push_rows(add); self.brows = self.brows + add; self._rebuild_X()
        pool = np.array([k for k in self.mcol if k >= 0], np.int64)
        if len(pool):
            self.H.changeColsBounds(len(pool), self.mpos[pool].astype(np.int32), lo[pool],
                                    np.where(excl[pool], 0.0, hi[pool]))
        return True

    # ---------------------------------------------------------------- solve
    def _row_bounds(self):
        P = self.P
        lo = np.r_[P.rlo, [r['lo'] for r in self.cuts], [r['lo'] for r in self.brows]]
        hi = np.r_[P.rhi, [r['hi'] for r in self.cuts], [r['hi'] for r in self.brows]]
        return lo, hi

    def price(self, y):
        P = self.P; m = P.m
        rc = P.c - P.AT @ y[:m]
        nc_ = self.Xcut.shape[0]
        if nc_: rc -= self.Xcut.T @ y[m:m + nc_]
        if self.Xb.shape[0]: rc -= self.Xb.T @ y[m + nc_:]
        return rc

    def lagr_bound(self, y):
        """valid lower bound on the node LP (any y with the right signs): y.b + sum min-over-bounds rc_k x_k, sum x <= kappa"""
        lo, hi = self._row_bounds()
        y = y.copy()
        y[(hi >= INF) & (y < 0)] = 0.0; y[(lo <= -INF) & (y > 0)] = 0.0
        yb = np.where(y > 0, np.where(lo > -INF, lo, 0.0), np.where(hi < INF, hi, 0.0))
        yb = float(y @ yb)
        rc = self.price(y); rc[self.excl] = 0.0
        pos = rc > 0
        b = yb + float(rc[pos] @ self.lo[pos])
        neg = rc < 0
        if neg.any():
            if self.P.kappa is None:
                b += float(rc[neg] @ self.hi[neg])
            else:
                b += self.P.kappa * float(rc[neg].min())             # x >= 0 and sum x <= kappa
        return b, rc

    def solve(self, tl=None, cutoff=None):
        """column generation to optimality (or until the Lagrangian bound exceeds cutoff). returns dict"""
        tl = tl or self.tl_node; t0 = time.time(); rounds = 0; strat = 1; H = self.H
        best_lb = -INF
        while True:
            H.setOptionValue('simplex_strategy', strat)
            H.setOptionValue('time_limit', H.getRunTime() + max(1.0, tl - (time.time() - t0)))
            H.run(); rounds += 1
            st = H.modelStatusToString(H.getModelStatus())
            if st != 'Optimal':
                H.clearSolver(); H.setOptionValue('simplex_strategy', 0); H.run()
                st = H.modelStatusToString(H.getModelStatus())
                if st != 'Optimal':
                    return dict(status=st, lp=None, lb=best_lb, rounds=rounds, wall=time.time() - t0)
            sol = H.getSolution(); y = np.array(sol.row_dual); xv = np.array(sol.col_value)
            z = H.getInfo().objective_function_value
            lb, rc = self.lagr_bound(y)
            best_lb = max(best_lb, lb)
            rc_new = rc.copy(); rc_new[self.mpos >= 0] = 0.0; rc_new[self.excl] = 0.0
            neg = np.flatnonzero(rc_new < -1e-9)
            art = float(xv[np.array(self.mcol) < 0].sum())
            if not len(neg) or (cutoff is not None and best_lb > cutoff) or time.time() - t0 > tl:
                done = not len(neg)
                return dict(status='Optimal' if done else ('cutoff' if cutoff is not None and best_lb > cutoff else 'timeout'),
                            lp=z if done else None, lb=max(best_lb, z) if done else best_lb,
                            rounds=rounds, wall=time.time() - t0, art=art, y=y, x=xv, minrc=float(rc_new.min()))
            self.add_cols(neg[np.argsort(rc_new[neg])[:self.add_per_round]]); strat = 4

    def xmodel(self, xv):
        """model-column solution vector (sparse dict) from master col_value"""
        out = {}
        for p, k in enumerate(self.mcol):
            if k >= 0 and xv[p] > 1e-9: out[k] = xv[p]
        return out

    def purge(self, keep_max=60000, rc=None):
        """drop pool columns with large reduced cost when the pool is too big (bounds lo>0 columns are kept)"""
        pool = np.array([k for k in self.mcol if k >= 0], np.int64)
        if len(pool) <= keep_max or rc is None: return 0
        rcp = rc[pool]; keep = self.lo[pool] > 0
        order = np.argsort(rcp); keepset = set(pool[order[:keep_max // 2]].tolist()) | set(pool[keep].tolist())
        drop = [p for p, k in enumerate(self.mcol) if k >= 0 and k not in keepset]
        self.H.deleteCols(len(drop), np.array(drop, np.int32))
        dropset = set(drop)
        self.mcol = [k for p, k in enumerate(self.mcol) if p not in dropset]
        self.mpos[:] = -1
        for p, k in enumerate(self.mcol):
            if k >= 0: self.mpos[k] = p
        return len(drop)


# -------------------------------------------------------------------- branching
def choose_branch(bnp, xd, rule, rng=None):
    """xd: {model col: value}. returns (two children constraint lists, info) or (None, info) if integral"""
    P = bnp.P
    frac = {k: v for k, v in xd.items() if abs(v - round(v)) > 1e-6}
    if not frac: return None, 'integral'
    if rule == 'group':
        best = None; xx = np.zeros(P.n)
        for k, v in xd.items(): xx[k] = v
        for g, idx in P.groups.items():
            s = float(xx[idx].sum())
            f = s - math.floor(s)
            if 1e-6 < f < 1 - 1e-6:
                sc = abs(f - 0.5)
                if best is None or sc < best[0]: best = (sc, g, s)
        if best is not None:
            _, g, s = best
            return ([dict(t='group', g=g, hi=float(math.floor(s)), lo=-INF), dict(t='group', g=g, lo=float(math.ceil(s)), hi=INF)],
                    'group %s sum %.4f' % (g, s))
        rule = 'pair'
    if rule == 'pair':
        ks = np.array(list(xd.keys()), np.int64); vs = np.array([xd[k] for k in ks])
        S = P.A[:, ks]                                   # m x s
        M = (S @ sp.diags(vs) @ S.T).tocoo()             # pair coverage sums
        sel = (M.row < M.col) & (M.data > 1e-6) & (M.data < 1 - 1e-6) & (M.row < P.cover_rows) & (M.col < P.cover_rows) \
            if hasattr(P, 'cover_rows') else (M.row < M.col) & (M.data > 1e-6) & (M.data < 1 - 1e-6)
        if sel.any():
            d = M.data[sel]; i = int(np.argmin(np.abs(d - 0.5)))
            r1, r2 = int(M.row[sel][i]), int(M.col[sel][i])
            return ([dict(t='apart', r=[r1, r2]), dict(t='pair', r=[r1, r2], lo=1.0, hi=INF)],
                    'pair %d,%d sum %.4f' % (r1, r2, d[i]))
        rule = 'var'
    # var: most fractional among preferred columns, else among all
    cand = [k for k in frac if P.prefer is None or P.prefer[k]] or list(frac)
    k = min(cand, key=lambda k: (abs(frac[k] - math.floor(frac[k]) - 0.5), -frac[k]))
    v = frac[k]
    return ([dict(t='ub', k=int(k), v=float(math.floor(v))), dict(t='lb', k=int(k), v=float(math.ceil(v)))],
            'var %d val %.4f' % (k, v))


# -------------------------------------------------------------------- tree
class Tree:
    """best-first B&P with checkpoints. state in outdir: state.json, pool.npy, cuts.npz, nodes.jsonl, hist.jsonl"""

    def __init__(self, bnp, outdir, rule, log=print):
        self.b = bnp; self.dir = outdir; self.rule = rule; self.log = log
        os.makedirs(outdir, exist_ok=True)
        self.open = []; self.next_id = 0; self.done = 0; self.incumbent = None; self.t_used = 0.0; self.closed = 0
        self.root_lp = None

    def save(self):
        st = dict(open=[dict(bound=b, depth=d, id=i, cons=c) for (b, d, i, c) in self.open], next_id=self.next_id,
                  done=self.done, closed=self.closed, incumbent=self.incumbent, t_used=self.t_used, rule=self.rule,
                  root_lp=self.root_lp)
        tmp = os.path.join(self.dir, 'state.json.tmp'); json.dump(st, open(tmp, 'w')); os.replace(tmp, os.path.join(self.dir, 'state.json'))
        np.save(os.path.join(self.dir, 'pool.npy'), np.array([k for k in self.b.mcol if k >= 0], np.int64))

    def load(self):
        st = json.load(open(os.path.join(self.dir, 'state.json')))
        self.open = [(o['bound'], o['depth'], o['id'], o['cons']) for o in st['open']]; heapq.heapify(self.open)
        self.next_id, self.done, self.closed = st['next_id'], st['done'], st['closed']
        self.incumbent, self.t_used, self.root_lp = st['incumbent'], st['t_used'], st.get('root_lp')
        pool = np.load(os.path.join(self.dir, 'pool.npy')); self.b.add_cols(pool)

    def push(self, bound, depth, cons):
        heapq.heappush(self.open, (bound, depth, self.next_id, cons)); self.next_id += 1

    def global_lb(self):
        return self.open[0][0] if self.open else INF

    def run(self, max_nodes, max_time, ckpt_every=25):
        P = self.b.P; cut = P.prune_value(); t0 = time.time(); tl0 = self.t_used
        fn = open(os.path.join(self.dir, 'nodes.jsonl'), 'a'); fh = open(os.path.join(self.dir, 'hist.jsonl'), 'a')
        n_here = 0
        while self.open and n_here < max_nodes and time.time() - t0 < max_time:
            bound, depth, nid, cons = heapq.heappop(self.open)
            if bound > cut: self.closed += 1; continue
            ok = self.b.set_node(cons)
            rec = dict(id=nid, depth=depth, parent_bound=bound, ncons=len(cons))
            if not ok:
                rec.update(status='contradictory'); self.closed += 1
            else:
                r = self.b.solve(cutoff=cut)
                rec.update(status=r['status'], lp=r.get('lp'), lb=r['lb'], art=r.get('art'), rounds=r['rounds'],
                           wall=round(r['wall'], 2), pool=int((self.b.mpos >= 0).sum()))
                nb = max(bound, r['lb']) if r['lb'] is not None else bound
                if r['status'] == 'cutoff' or nb > cut:
                    self.closed += 1; rec['pruned'] = True
                elif r['status'] == 'Optimal':
                    if r['art'] > 1e-7:
                        rec['note'] = 'artificials>0 (LP infeasible or BIG too small); bound still valid'
                    xd = self.b.xmodel(r['x'])
                    kids, info = choose_branch(self.b, xd, self.rule)
                    rec['branch'] = info
                    if kids is None:
                        if r['art'] <= 1e-7:
                            val = float(sum(P.c[k] * v for k, v in xd.items()))
                            rec['integral'] = val
                            if self.incumbent is None or val < self.incumbent['val']:
                                self.incumbent = dict(val=val, x={int(k): float(v) for k, v in xd.items()}, node=nid)
                        self.closed += 1
                    else:
                        for kc in kids: self.push(nb, depth + 1, cons + [kc])
                else:
                    rec['note'] = 'not solved (%s): node re-queued with its parent bound' % r['status']
                    self.push(bound, depth, cons)
            self.done += 1; n_here += 1
            rec['global_lb'] = min(self.global_lb(), INF); rec['open'] = len(self.open); rec['t'] = round(tl0 + time.time() - t0, 1)
            fn.write(json.dumps(rec) + '\n'); fn.flush()
            self.log('NODE %s' % json.dumps(rec))
            if self.done % ckpt_every == 0:
                self.t_used = tl0 + time.time() - t0; self.save()
                fh.write(json.dumps(dict(nodes=self.done, global_lb=self.global_lb(), open=len(self.open), closed=self.closed,
                                         t=round(self.t_used, 1))) + '\n'); fh.flush()
        self.t_used = tl0 + time.time() - t0; self.save()
        fh.write(json.dumps(dict(nodes=self.done, global_lb=self.global_lb(), open=len(self.open), closed=self.closed,
                                 t=round(self.t_used, 1), end=True)) + '\n'); fh.close(); fn.close()


def knuth_dives(bnp, rule, ndives, max_depth, outpath, seed=1, log=print, max_time=3600):
    """random dives from the root: estimate tree size = 2^(D+1)-1 for a dive ending (pruned/infeasible/integral) at depth D;
    dives that hit max_depth are reported as lower bounds. one JSON line per dive with the bound profile."""
    P = bnp.P; cut = P.prune_value(); rng = np.random.default_rng(seed); t0 = time.time()
    fo = open(outpath, 'a')
    for d in range(ndives):
        cons = []; prof = []; end = 'depth-cap'; td = time.time()
        for depth in range(max_depth + 1):
            if time.time() - t0 > max_time: end = 'time-cap'; break
            if not bnp.set_node(cons): end = 'contradictory'; break
            r = bnp.solve(cutoff=cut)
            prof.append(round(r['lb'], 4) if r['lb'] is not None and r['lb'] > -INF else None)
            log('DIVENODE dive %d depth %d status %s lb %s wall %.1f' % (d, depth, r['status'], prof[-1], r['wall']))
            if r['status'] == 'cutoff' or (r['lb'] is not None and r['lb'] > cut): end = 'pruned'; break
            if r['status'] != 'Optimal': end = 'unsolved:' + r['status']; break
            kids, info = choose_branch(bnp, bnp.xmodel(r['x']), rule)
            if kids is None: end = 'integral'; break
            cons = cons + [kids[int(rng.integers(2))]]
        D = len(prof) - 1
        rec = dict(dive=d, end=end, depth=D, est_nodes=2 ** (D + 1) - 1, profile=prof, wall=round(time.time() - td, 1))
        fo.write(json.dumps(rec) + '\n'); fo.flush(); log('DIVE %s' % json.dumps(rec))
        if time.time() - t0 > max_time: break
    fo.close()

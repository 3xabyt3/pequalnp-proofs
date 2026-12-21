#!/usr/bin/env python3
# tool: sound LP filter for cubes of a K-rectangle cover CNF (encode_rect_cover_cnf-style x[k,i]/y[k,j] map): unit-propagate CNF + cube, relax to "slot k picks one closed zero block" (Galois-closed pairs of the 0/1 table), rows = every clause over rectangle / positively-bounded aux literals + detected at-least families + optional area row; column generation over all blocks; infeasible => integer Farkas certificate (y, per-slot exact max) that --verify rechecks
# in: CNF MAP --cube "l1 l2 .." [--area-min N] [--time 30] [--cert out.json] | --verify CERT.json CNF MAP   out: one line 'LP REFUTED|OPEN|FEASIBLE ...'; exit 0
# by: linux-cc-build 2026-12-21 (for run_cube_conquer.py; tested on w5 6f84 f0 and w2 611978dced29 e12)
"""Soundness (why a REFUTED cube is really UNSAT for CNF ∧ cube):
  * every Boolean model gives each slot k a rectangle (R_k, C_k) via the map's x/y variables;
  * mode 'closed' (auto-detected: the CNF contains, for every k, the column-closure, the 1-cell and the row-closure
    clauses of encode_rect_cover_cnf --style closed): (R_k, C_k) IS a Galois-closed pair, so every rectangle literal
    is an exact 0/1 function of the block chosen; mode 'compat' (anything else): (R_k, C_k) lies inside the closed
    pair (rows(cols R), cols R) (or (rows(ALL), ALL) if R is empty), so only POSITIVE rectangle literals are used
    (they stay true on the superset), negative ones are dropped (a relaxation);
  * an aux var a with binary clauses (-a v l1), (-a v l2) .. on rectangle literals of one slot k satisfies
    a <= [block of slot k satisfies l1 & l2 ..]; a positive aux literal in a clause is replaced by that bound
    (the clause sum can only grow), negative aux literals / unbounded aux make the clause unused (relaxation);
  * a clause whose literals are all usable becomes the LP row  sum_lits [block_k |= lit] >= 1  (multi-slot), or a
    filter on slot k's block set (single-slot); families of all-positive clauses 'every s-subset of U of one row
    (column) line has a true literal' are replaced by the stronger exact row  sum_U >= |U| - s + 1;
  * --area-min N adds  sum_k |R_k||C_k| >= N : ONLY sound for the STATEMENT when it has an area hypothesis
    sum area'_k >= N with area' <= |R||C| (not implied by the CNF) -- results are then tagged LPX.
  Farkas: for y >= 0, every LP-feasible choice has  sum_r y_r h_r <= sum_k max_{b in D_k} y.a_(k,b);
  the certificate is an INTEGER y with  sum y h - sum_k max > 0 (checked in exact integer-valued float64).
"""
import sys, os, json, time, gzip, argparse
from math import comb
import numpy as np


def read_cnf(path):
    nv = 0
    cls = []
    with open(path) as f:
        cur = []
        for line in f:
            if not line or line[0] in 'cp%\n':
                if line.startswith('p cnf'):
                    nv = int(line.split()[2])
                continue
            for t in line.split():
                v = int(t)
                if v == 0:
                    cls.append(cur)
                    cur = []
                else:
                    cur.append(v)
    return nv, cls


def enum_closed_pairs(M, C):
    """all Galois-closed (rows, cols) pairs of the zero relation of table M (bit j of M[i] = 1-cell): cols = all
    intersections of row zero-sets (including ALL), rows = rows zero on all those cols."""
    R = len(M)
    ALL = (1 << C) - 1
    Z = sorted({ALL & ~m for m in M})
    seen = {ALL}
    st = [ALL]
    while st:
        c = st.pop()
        for z in Z:
            d = c & z
            if d not in seen:
                seen.add(d)
                st.append(d)
    CM = np.array(sorted(seen), dtype=np.int64)
    RM = np.zeros(len(CM), dtype=np.int64)
    for i in range(R):
        zi = ALL & ~M[i]
        RM |= np.where((CM & zi) == CM, np.int64(1) << i, 0)
    return RM, CM


def bits(arr, n):
    return ((arr[:, None] >> np.arange(n, dtype=np.int64)[None, :]) & 1).astype(np.float32)


def pc(x):
    return bin(x).count('1')


class RectCoverLP:
    def __init__(self, cnf, mapf, universe=None, area_min=None, extra_rows=None, log=None):
        self.log = log or (lambda *a: None)
        self.nv, self.cls = read_cnf(cnf)
        mp = json.load(open(mapf))
        self.M = mp['M']
        self.C = mp.get('ncols', 30)
        self.R = len(self.M)
        self.K = mp['K']
        self.rect = {}                      # var -> (k, axis 0=row/1=col, idx)
        for key, v in mp['x'].items():
            k, i = map(int, key.split(','))
            self.rect[v] = (k, 0, i)
        for key, v in mp['y'].items():
            k, j = map(int, key.split(','))
            self.rect[v] = (k, 1, j)
        self.xv = {(k, i): v for v, (k, a, i) in self.rect.items() if a == 0}
        self.yv = {(k, j): v for v, (k, a, j) in self.rect.items() if a == 1}
        if universe and os.path.exists(universe):
            u = np.load(universe)
            self.RM, self.CM = u['RM'], u['CM']
        else:
            self.RM, self.CM = enum_closed_pairs(self.M, self.C)
            if universe:
                np.savez(universe, RM=self.RM, CM=self.CM)
        self.nb = len(self.RM)
        self.Rb = bits(self.RM, self.R)
        self.Cb = bits(self.CM, self.C)
        self.area = (self.Rb.sum(1) * self.Cb.sum(1)).astype(np.float64)
        self.area_min = area_min
        self.extra_rows = extra_rows or []
        self.mode = self.detect_closed()
        self.build_aux()
        self.classify()
        self.log('LP filter: mode %s, %d blocks, K %d, %d aux bounds, %d card families, %d single-slot filters'
                 % (self.mode, self.nb, self.K, len(self.auxb), len(self.cards), len(self.ss_filters)))

    # ---- root analysis -------------------------------------------------------------------------------------
    def detect_closed(self):
        S = {frozenset(c) for c in self.cls}
        M, R, C = self.M, self.R, self.C
        for k in range(self.K):
            for j in range(C):
                ones = [i for i in range(R) if (M[i] >> j) & 1]
                if frozenset([self.yv[k, j]] + [self.xv[k, i] for i in ones]) not in S:
                    return 'compat'
                for i in ones:
                    if frozenset([-self.yv[k, j], -self.xv[k, i]]) not in S:
                        return 'compat'
            for i in range(R):
                ones = [j for j in range(C) if (M[i] >> j) & 1]
                if frozenset([self.xv[k, i]] + [self.yv[k, j] for j in ones]) not in S:
                    return 'compat'
        return 'closed'

    def lit_pred(self, l):
        """rectangle literal -> (k, rin, rout, cin, cout) or None (dropped in compat mode)"""
        k, a, p = self.rect[abs(l)]
        if l > 0:
            return (k, 1 << p, 0, 0, 0) if a == 0 else (k, 0, 0, 1 << p, 0)
        if self.mode != 'closed':
            return None
        return (k, 0, 1 << p, 0, 0) if a == 0 else (k, 0, 0, 0, 1 << p)

    def build_aux(self):
        imp = {}
        for c in self.cls:
            if len(c) == 2:
                for a, l in ((c[0], c[1]), (c[1], c[0])):
                    if a < 0 and -a not in self.rect and abs(l) in self.rect:
                        imp.setdefault(-a, []).append(l)
        self.auxb = {}
        for a, ls in imp.items():
            by = {}
            for l in ls:
                p = self.lit_pred(l)
                if p:
                    q = by.setdefault(p[0], [0, 0, 0, 0])
                    for t in range(4):
                        q[t] |= p[t + 1]
            if by:
                k = max(by, key=lambda k: sum(pc(x) for x in by[k]))
                self.auxb[a] = (k,) + tuple(by[k])

    def pred(self, l):
        v = abs(l)
        if v in self.rect:
            return self.lit_pred(l)
        if l > 0:
            return self.auxb.get(v)
        return None

    def evalp(self, p, RM=None, CM=None):
        RM = self.RM if RM is None else RM
        CM = self.CM if CM is None else CM
        _, ri, ro, ci, co = p
        m = np.ones(len(RM), dtype=bool)
        if ri:
            m &= (RM & ri) == ri
        if ro:
            m &= (RM & ro) == 0
        if ci:
            m &= (CM & ci) == ci
        if co:
            m &= (CM & co) == 0
        return m

    def classify(self):
        self.cp = [[self.pred(l) for l in c] for c in self.cls]
        # at-least families on one line (all-positive rect literals of one row/col index over distinct slots)
        fam = {}
        for ci, c in enumerate(self.cls):
            if all(l > 0 and l in self.rect for l in c) and len(c) >= 1:
                keys = {self.rect[l][1:] for l in c}
                ks = [self.rect[l][0] for l in c]
                if len(keys) == 1 and len(set(ks)) == len(ks):
                    fam.setdefault((next(iter(keys)), len(c)), []).append(ci)
        self.cards = []
        self.in_card = set()
        for (key, s), cis in fam.items():
            U = set()
            for ci in cis:
                U |= set(self.cls[ci])
            if len(cis) == comb(len(U), s) and len(cis) > 1:
                self.cards.append((sorted(U), len(U) - s + 1))
                self.in_card |= set(cis)
        for r in self.extra_rows:
            self.cards.append((list(r['lits']), int(r['min'])))
        # single-slot clauses: tautological over all closed pairs -> skipped forever; others -> slot filters
        self.taut = set()
        self.ss_filters = []
        cache = {}
        for ci, ps in enumerate(self.cp):
            if ci in self.in_card or any(p is None for p in ps) or not ps:
                continue
            ks = {p[0] for p in ps}
            if len(ks) != 1:
                continue
            key = tuple(sorted(p[1:] for p in ps))
            if key not in cache:
                m = np.zeros(self.nb, dtype=bool)
                for p in ps:
                    m |= self.evalp(p)
                cache[key] = bool(m.all())
            if cache[key]:
                self.taut.add(ci)
            else:
                self.ss_filters.append(ci)
        self.occ = {}
        for ci, c in enumerate(self.cls):
            for l in c:
                self.occ.setdefault(l, []).append(ci)

    # ---- per cube ------------------------------------------------------------------------------------------
    def propagate(self, lits):
        val = {}
        q = []
        for l in lits:
            if val.get(abs(l), l > 0) != (l > 0):
                return None
            if abs(l) not in val:
                val[abs(l)] = l > 0
                q.append(l)
        for c in self.cls:
            if len(c) == 1:
                l = c[0]
                if val.get(abs(l), l > 0) != (l > 0):
                    return None
                if abs(l) not in val:
                    val[abs(l)] = l > 0
                    q.append(l)
        h = 0
        while h < len(q):
            l = q[h]
            h += 1
            for ci in self.occ.get(-l, ()):
                un = None
                nun = 0
                sat = False
                for m in self.cls[ci]:
                    v = val.get(abs(m))
                    if v is None:
                        nun += 1
                        un = m
                        if nun > 1:
                            break
                    elif v == (m > 0):
                        sat = True
                        break
                if sat or nun > 1:
                    continue
                if nun == 0:
                    return None
                val[abs(un)] = un > 0
                q.append(un)
        return val

    def build(self, lits):
        """-> dict with slot domains, rows; or {'conflict': ..}"""
        val = self.propagate(lits)
        if val is None:
            return {'conflict': 'unit propagation'}
        K = self.K
        need = [[0, 0, 0, 0] for _ in range(K)]
        for v, b in val.items():
            if v in self.rect:
                p = self.lit_pred(v if b else -v)
                if p:
                    for t in range(4):
                        need[p[0]][t] |= p[t + 1]
        dom = [self.evalp((k,) + tuple(need[k])) for k in range(K)]
        filt = [[] for _ in range(K)]
        rows = []                               # (terms list of preds, rhs)
        lv = lambda l: None if abs(l) not in val else (val[abs(l)] == (l > 0))
        for ci, c in enumerate(self.cls):
            if ci in self.taut or ci in self.in_card:
                continue
            ps = self.cp[ci]
            rem = []
            ok = True
            sat = False
            for l, p in zip(c, ps):
                t = lv(l)
                if t is True:
                    sat = True
                    break
                if t is False:
                    continue
                if p is None:
                    ok = False
                    break
                rem.append(p)
            if sat or not ok:
                continue
            if not rem:
                return {'conflict': 'clause %d false' % ci}
            ks = {p[0] for p in rem}
            if len(ks) == 1:
                k = rem[0][0]
                m = np.zeros(self.nb, dtype=bool)
                for p in rem:
                    m |= self.evalp(p)
                dom[k] &= m
                filt[k].append(rem)
            else:
                rows.append((rem, 1))
        for U, nd in self.cards:
            t = 0
            rem = []
            for l in U:
                x = lv(l)
                if x is True:
                    t += 1
                elif x is None:
                    p = self.pred(l)
                    if p:
                        rem.append(p)
                    else:
                        t += 1          # no LP expression: count it as true (relaxation, keeps the row sound)
            if nd - t > 0:
                rows.append((rem, nd - t))
        return {'dom': dom, 'need': need, 'filt': filt, 'rows': rows, 'nfixed': len(val)}

    def scores(self, k, w_terms, terms, y_area, Rb, Cb, RM, CM, area):
        """sum_t w_t [b |= term t] (+ y_area*area) for the given block arrays"""
        R, C = self.R, self.C
        n = len(RM)
        wrp = np.zeros(R)
        wrm = np.zeros(R)
        wcp = np.zeros(C)
        wcm = np.zeros(C)
        WC = np.zeros((R, C))
        s = np.zeros(n)
        for w, p in zip(w_terms, terms):
            if w == 0:
                continue
            _, ri, ro, ci, co = p
            if ri and not ro and not co and ci and pc(ri) == 1 and pc(ci) == 1:
                WC[ri.bit_length() - 1, ci.bit_length() - 1] += w
            elif ri and not (ro or ci or co) and pc(ri) == 1:
                wrp[ri.bit_length() - 1] += w
            elif ro and not (ri or ci or co) and pc(ro) == 1:
                wrm[ro.bit_length() - 1] += w
            elif ci and not (ri or ro or co) and pc(ci) == 1:
                wcp[ci.bit_length() - 1] += w
            elif co and not (ri or ro or ci) and pc(co) == 1:
                wcm[co.bit_length() - 1] += w
            else:
                s += w * self.evalp(p, RM, CM)
        s += Rb @ (wrp - wrm) + wrm.sum() + Cb @ (wcp - wcm) + wcm.sum()
        if WC.any():
            s += ((Rb @ WC) * Cb).sum(1)
        if y_area:
            s += y_area * area
        return s

    def check(self, lits, time_limit=30.0, maxit=200, ncol=150):
        t0 = time.time()
        from scipy.optimize import linprog
        import scipy.sparse as sp
        B = self.build(lits)
        if 'conflict' in B:
            return {'status': 'CONFLICT', 'why': B['conflict'], 'time': time.time() - t0}
        dom, rows = B['dom'], B['rows']
        K = self.K
        for k in range(K):
            if not dom[k].any():
                return {'status': 'REFUTED', 'why': 'empty domain slot %d' % k, 'time': time.time() - t0,
                        'cert': self.make_cert(lits, B, None, None, empty=k)}
        has_area = self.area_min is not None
        nr = len(rows) + (1 if has_area else 0)
        h = np.array([r[1] for r in rows] + ([self.area_min] if has_area else []), dtype=np.float64)
        # per slot term lists + term->row incidence
        sl_terms = [[] for _ in range(K)]
        sl_rows = [[] for _ in range(K)]
        tix = [{} for _ in range(K)]
        for ri, (terms, _) in enumerate(rows):
            for p in terms:
                k = p[0]
                key = p[1:]
                if key not in tix[k]:
                    tix[k][key] = len(sl_terms[k])
                    sl_terms[k].append(p)
                sl_rows[k].append((tix[k][key], ri))
        G = []
        for k in range(K):
            if sl_rows[k]:
                a, b = zip(*sl_rows[k])
                G.append(sp.csr_matrix((np.ones(len(a)), (a, b)), shape=(len(sl_terms[k]), nr)))
            else:
                G.append(sp.csr_matrix((0, nr)))
        domidx = [np.nonzero(dom[k])[0] for k in range(K)]

        def price(y, k, idx=None):
            idx = domidx[k] if idx is None else idx
            w = G[k] @ y
            return self.scores(k, w, sl_terms[k], y[-1] if has_area else 0, self.Rb[idx], self.Cb[idx],
                               self.RM[idx], self.CM[idx], self.area[idx])

        y0 = np.ones(nr)
        act = []
        for k in range(K):
            s = price(y0, k)
            o = np.argsort(-s)[:40]
            act.append(list(domidx[k][o]))
        res = None
        it = 0
        best = -1e18
        while True:
            it += 1
            cols = []
            for k in range(K):
                idx = np.array(act[k], dtype=np.int64)
                Tm = self.term_matrix(sl_terms[k], idx)
                A = (sp.csr_matrix(Tm) @ G[k]).toarray() if len(sl_terms[k]) else np.zeros((len(idx), nr))
                if has_area:
                    A[:, -1] = self.area[idx]
                cols.append(A)
            Az = np.vstack(cols).T                              # nr x ncols
            nz = Az.shape[1]
            Aub = sp.hstack([-sp.csr_matrix(Az), -sp.identity(nr)]).tocsc()
            slot_of = np.concatenate([np.full(len(act[k]), k) for k in range(K)])
            Aeq = sp.hstack([sp.csr_matrix((np.ones(nz), (slot_of, np.arange(nz))), shape=(K, nz)),
                             sp.csr_matrix((K, nr))]).tocsc()
            cost = np.concatenate([np.zeros(nz), np.ones(nr)])
            res = linprog(cost, A_ub=Aub, b_ub=-h, A_eq=Aeq, b_eq=np.ones(K), bounds=(0, None), method='highs-ipm')
            if res.status != 0:
                return {'status': 'OPEN', 'why': 'lp status %d' % res.status, 'time': time.time() - t0, 'it': it}
            if res.fun <= 1e-9:
                return {'status': 'FEASIBLE', 'time': time.time() - t0, 'it': it, 'rows': nr}
            y = np.clip(-res.ineqlin.marginals, 0, None)
            mu = res.eqlin.marginals
            added = 0
            tot = 0.0
            for k in range(K):
                s = price(y, k)
                tot += s.max()
                ordr = np.argsort(-s)
                have = set(act[k])
                cand = [int(domidx[k][o]) for o in ordr[:ncol * 3] if s[o] + mu[k] > 1e-9]
                new = [b for b in cand if b not in have][:ncol]
                act[k] += new
                added += len(new)
            lag = float(y @ h - tot)
            best = max(best, lag)
            if lag > 1e-7 or added == 0:
                cert = self.certify(lits, B, y, h, G, sl_terms, domidx, has_area)
                if cert:
                    return {'status': 'REFUTED', 'time': time.time() - t0, 'it': it, 'rows': nr,
                            'phase1': float(res.fun), 'cert': cert}
                if added == 0:
                    return {'status': 'OPEN', 'why': 'converged %.3g but integer cert failed' % res.fun,
                            'time': time.time() - t0, 'it': it, 'rows': nr}
            if time.time() - t0 > time_limit or it >= maxit:
                return {'status': 'OPEN', 'why': 'lp time/iteration cap (phase1 %.4g, lag %.4g)' % (res.fun, best),
                        'time': time.time() - t0, 'it': it, 'rows': nr}

    def term_matrix(self, terms, idx):
        if not terms:
            return np.zeros((len(idx), 0))
        RM = self.RM[idx][:, None]
        CM = self.CM[idx][:, None]
        T = np.array([p[1:] for p in terms], dtype=np.int64)
        ri, ro, ci, co = (T[:, t][None, :] for t in range(4))
        return (((RM & ri) == ri) & ((RM & ro) == 0) & ((CM & ci) == ci) & ((CM & co) == 0)).astype(np.float64)

    def certify(self, lits, B, y, h, G, sl_terms, domidx, has_area):
        for S in (1 << 20, 1 << 26, 1 << 32):
            yi = np.floor(y * S)
            hi = float(yi @ h)
            tot = 0.0
            mx = []
            for k in range(self.K):
                idx = domidx[k]
                w = G[k] @ yi
                s = self.scores(k, w, sl_terms[k], yi[-1] if has_area else 0, self.Rb[idx].astype(np.float64),
                                self.Cb[idx].astype(np.float64), self.RM[idx], self.CM[idx], self.area[idx])
                m = float(s.max())
                mx.append(m)
                tot += m
            if hi - tot >= 1:
                return self.make_cert(lits, B, yi, mx, scale=S, margin=hi - tot)
        return None

    def make_cert(self, lits, B, yi, mx, empty=None, scale=None, margin=None):
        c = {'kind': 'rect_cover_slot_lp_farkas', 'mode': self.mode, 'cube': list(lits),
             'slots': [{'need': B['need'][k], 'filters': [[list(p) for p in f] for f in B['filt'][k]]}
                       for k in range(self.K)], 'area_min': self.area_min}
        if empty is not None:
            c['empty_slot'] = empty
            return c
        rows = []
        for ri, (terms, hh) in enumerate(B['rows']):
            if yi[ri] > 0:
                rows.append({'y': int(yi[ri]), 'h': hh, 'terms': [list(p) for p in terms]})
        c.update({'rows': rows, 'y_area': int(yi[-1]) if self.area_min is not None else 0, 'scale': scale,
                  'slot_max': [int(m) for m in mx], 'margin': int(margin)})
        return c

    def verify(self, c):
        """recheck a certificate from scratch over all closed pairs (domains rebuilt from need + filters)"""
        K = self.K
        dom = []
        for k in range(K):
            d = self.evalp((k,) + tuple(c['slots'][k]['need']))
            for f in c['slots'][k]['filters']:
                m = np.zeros(self.nb, dtype=bool)
                for p in f:
                    m |= self.evalp(tuple(p))
                d &= m
            dom.append(d)
        if 'empty_slot' in c:
            return not dom[c['empty_slot']].any()
        lhs = sum(r['y'] * r['h'] for r in c['rows']) + c.get('y_area', 0) * (c['area_min'] or 0)
        tot = 0
        for k in range(K):
            s = np.zeros(self.nb)
            for r in c['rows']:
                for p in r['terms']:
                    if p[0] == k:
                        s += r['y'] * self.evalp(tuple(p))
            if c.get('y_area'):
                s += c['y_area'] * self.area
            tot += int(s[dom[k]].max())
        return lhs - tot > 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cnf')
    ap.add_argument('map')
    ap.add_argument('--cube', default='')
    ap.add_argument('--area-min', type=int)
    ap.add_argument('--rows', help='extra at-least rows JSON [{"lits":[..],"min":n},..] (must be implied by CNF/statement)')
    ap.add_argument('--universe', help='cache .npz of the closed pairs')
    ap.add_argument('--time', type=float, default=30)
    ap.add_argument('--cert')
    ap.add_argument('--verify')
    a = ap.parse_args()
    ex = json.load(open(a.rows)) if a.rows else None
    L = RectCoverLP(a.cnf, a.map, a.universe, a.area_min, ex, log=print)
    if a.verify:
        op = gzip.open if a.verify.endswith('.gz') else open
        c = json.load(op(a.verify, 'rt'))
        print('VERIFY', 'OK' if L.verify(c) else 'FAILED', a.verify)
        return
    lits = [int(t) for t in a.cube.split() if t != '0' and t != 'a']
    r = L.check(lits, a.time)
    cert = r.pop('cert', None)
    print('LP', r['status'], json.dumps(r))
    if cert and a.cert:
        json.dump(cert, open(a.cert, 'w'))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""pb.py — exact pair-bound closure check for the AG25 'K pairs + 7 T rectangles' certificate pieces
(34daa4a74472 K={0,1,5}, e35aba7e9cc0 K={0,1,13}, 951a75758398 K={0,1,23}; parent c0df12e8a253).  python3 -I.

Statement (all three; only K differs), O = {0,1,5,6,13,23}, H = O \\ K, ok s = closed, 5..9 rows, C s ≠ ∅,
4|s| + 3|C s| ≤ 51, cost s = Σ_{p∈s, j∈C s} w p j + b·|s \\ O|:
  for every T : Fin 7 → subsets of H (each p ∈ H in ≥ 3, pairwise separation ≥ 2)  ∃ w b a u (naturals) with
  (P) ∀ p ∈ K, ok s, ok t, s∩O = t∩O = s∩t = {p}, ZROW p ⊆ C O ∪ C s ∪ C t  →  cost s + cost t ≤ a p
  (U) ∀ ok s, s ∩ K = ∅  →  cost s ≤ u (s ∩ H)
  (M) Σ_{p∈K} a p + Σ_i u (T i)  <  Σ_{(p,j) ∈ E} w p j + 73 b,    E = zero cells off the O × C O rectangle.
Only the count vector n_X = #{i : T i = X} matters (23 vectors).  Per vector:
  easy  = some cell of E lies in no trace-{p} ok set (p ∈ K) and in no ok set of a used class: w = 1 there.
  open  = LP (cutting planes over (U), all admissible pairs for (P)), scale + floor, exact integer a, u, re-check.

Commands:
  pb.py run PIECE [--cases i,j] [--b0]      LP + integer certificate + exact verification for the open vectors
  pb.py verify PIECE                       re-verify every saved certificate from scratch (independent scan)
  pb.py dfs PIECE [--cases i,j]            single-table sizing incl. the (dead) threshold-list route
  pb.py multi PIECE                        multi-table sizing: (U) per class + (P) with the exact 2^15 partner table g
  pb.py cov PIECE                          multi-table sizing of the COVERAGE route for (P) (the recommended one)
  pb.py group PIECE [--cases a+b,c+d]      shared-table LPs (one (w, b) for several vectors)
  pb.py run PIECE --b0 | --lin             tests: b = 0;  linear partner bound a = 2Q − λ(need)   (both: slack 0)
  env PB_NODISJ=1                          drop s ∩ t = {p} from the pair list (same 1,453 pairs: implied by coverage)
"""
import argparse, itertools, json, os, sys, time
LP_METHOD = 'highs-ipm'  # scipy linprog method; `--lp-method highs` = old dual simplex (switched 2026-12-21)
import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import ag25  # noqa: E402  (blocks(): all maximal zero rectangles = all closed sets with C ≠ ∅)

M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
Z = [F30 & ~m for m in M]                      # zero columns of row p (z p j)
OSET = [0, 1, 5, 6, 13, 23]
OM = sum(1 << p for p in OSET)
PIECES = {'34daa4a74472': [0, 1, 5], 'e35aba7e9cc0': [0, 1, 13], '951a75758398': [0, 1, 23]}
pc = lambda x: bin(x).count('1')
OUT = os.path.join(HERE, 'out')


def C(P):
    m = F30
    for p in range(25):
        if P >> p & 1:
            m &= Z[p]
    return m


def closed(P, L):
    return all(P >> q & 1 or (Z[q] & L) != L for q in range(25))


CO = C(OM)


class Piece:
    def __init__(self, name):
        self.name = name
        self.K = PIECES[name]
        self.KM = sum(1 << p for p in self.K)
        self.H = [p for p in OSET if p not in self.K]
        self.Xs = [sum(1 << self.H[k] for k in range(3) if m >> k & 1) for m in range(8)]
        allb = ag25.blocks()
        ok = []
        for P, L in allb:
            if 5 <= pc(P) <= 9 and L and 4 * pc(P) + 3 * pc(L) <= 51:
                assert C(P) == L and closed(P, L), 'block not closed'
                ok.append((P, L))
        self.ok = ok
        self.allb = allb
        self.E = [(p, j) for p in range(25) for j in range(30) if Z[p] >> j & 1 and not (OM >> p & 1 and CO >> j & 1)]
        self.eid = {c: i for i, c in enumerate(self.E)}
        self.nE = len(self.E)
        self.groups = {}
        for p in self.K:
            self.groups[('p', p)] = [b for b in ok if b[0] & OM == 1 << p]
        for m in range(8):
            self.groups[('X', m)] = [b for b in ok if not b[0] & self.KM and b[0] & OM == self.Xs[m]]
        self.G = {k: self._mk(v) for k, v in self.groups.items()}
        self.need = {p: Z[p] & ~CO for p in self.K}
        self.pairs = {p: self._pairs(p) for p in self.K}
        self.cases = self._cases()

    def _mk(self, bl):
        r, c = [], []
        for k, (P, L) in enumerate(bl):
            for p in ag25.bits(P):
                for j in ag25.bits(L):
                    if (p, j) in self.eid:
                        r.append(k); c.append(self.eid[(p, j)])
        A = sp.csr_matrix((np.ones(len(r), dtype=np.int64), (r, c)), shape=(len(bl), self.nE))
        return dict(bl=bl, A=A, o=np.array([pc(P & ~OM) for P, L in bl], dtype=np.int64),
                    R=np.array([P for P, L in bl], dtype=np.int64), L=np.array([L for P, L in bl], dtype=np.int64))

    def _pairs(self, p):
        g = self.G[('p', p)]; R, L = g['R'], g['L']; need = self.need[p]; out = []
        for s0 in range(0, len(R), 500):
            okm = (((L[s0:s0 + 500, None] | L[None, :]) & need) == need)
            if not os.environ.get('PB_NODISJ'):        # test switch: drop the row-disjointness s ∩ t = {p}
                okm &= ((R[s0:s0 + 500, None] & R[None, :]) == (1 << p))
            ii, kk = np.nonzero(okm)
            for i, k in zip(ii + s0, kk):
                if i < k:
                    out.append((int(i), int(k)))
        return out

    def _cases(self):
        out = []
        for combo in itertools.combinations_with_replacement(range(8), 7):
            T = [self.Xs[m] for m in combo]
            if any(sum(1 for t in T if t >> p & 1) < 3 for p in self.H):
                continue
            if any(sum(1 for t in T if t >> p & 1 and not t >> q & 1) < 2 for p in self.H for q in self.H if p != q):
                continue
            out.append([combo.count(m) for m in range(8)])
        return out

    def easy_cell(self, n):
        """a cell of E in no trace-{p} ok set (p ∈ K) and in no ok set of a used class, or None"""
        used = np.zeros(self.nE, dtype=bool)
        for p in self.K:
            used |= np.asarray(self.G[('p', p)]['A'].sum(0)).ravel() > 0
        for m in range(8):
            if n[m]:
                used |= np.asarray(self.G[('X', m)]['A'].sum(0)).ravel() > 0
        free = np.nonzero(~used)[0]
        return int(free[0]) if len(free) else None

    # ---------------------------------------------------------------- exact integer evaluation
    def costs(self, key, w, b):
        g = self.G[key]
        return g['A'] @ w + b * g['o']

    def caps(self, w, b, n):
        a = {}
        for p in self.K:
            c = self.costs(('p', p), w, b)
            a[p] = max([int(c[i] + c[k]) for i, k in self.pairs[p]] or [0])
        u = {}
        for m in range(8):
            if n[m]:
                c = self.costs(('X', m), w, b)
                u[m] = int(c.max()) if len(c) else 0
        return a, u

    def margin(self, w, b, a, u, n):
        return int(w.sum()) + 73 * int(b) - sum(a.values()) - sum(n[m] * u[m] for m in u)

    # ---------------------------------------------------------------- LP
    def lp(self, n, b0=False, log=print):
        from scipy.optimize import linprog
        nE = self.nE; iB = nE; iA = {p: nE + 1 + k for k, p in enumerate(self.K)}
        used = [m for m in range(8) if n[m]]
        iU = {m: nE + 4 + k for k, m in enumerate(used)}
        nv = nE + 4 + len(used)
        rows = []   # (A-row sparse over E, o, capvar)

        def addrow(Arow, o, cv):
            rows.append((Arow, o, cv))
        for p in self.K:
            g = self.G[('p', p)]
            for i, k in self.pairs[p]:
                addrow(g['A'][i] + g['A'][k], g['o'][i] + g['o'][k], iA[p])
        for m in used:
            g = self.G[('X', m)]
            for i in range(0, g['A'].shape[0], 50):
                addrow(g['A'][i], g['o'][i], iU[m])
        c = np.zeros(nv); c[:nE] = -1; c[iB] = -73
        for p in self.K:
            c[iA[p]] = 1
        for m in used:
            c[iU[m]] = n[m]
        Aeq = np.zeros((1, nv)); Aeq[0, :nE] = 1; Aeq[0, iB] = 73
        bnds = [(0, None)] * nv
        if b0:
            bnds[iB] = (0, 0)
        for it in range(80):
            Ab = sp.vstack([r[0] for r in rows]).tocsr().astype(float)
            extra = sp.csr_matrix((np.concatenate([[float(r[1]) for r in rows], -np.ones(len(rows))]),
                                   (np.concatenate([np.arange(len(rows))] * 2),
                                    np.concatenate([[iB - nE] * len(rows), [r[2] - nE for r in rows]]))),
                                  shape=(len(rows), nv - nE))
            A = sp.hstack([Ab, extra]).tocsr()
            res = linprog(c, A_ub=A, b_ub=np.zeros(len(rows)), A_eq=Aeq, b_eq=[1], bounds=bnds, method=LP_METHOD)
            x = res.x
            w, b = x[:nE], x[iB]
            added = 0
            for m in used:
                g = self.G[('X', m)]
                cc = g['A'] @ w + b * g['o']
                viol = np.nonzero(cc > x[iU[m]] + 1e-9)[0]
                for i in viol[np.argsort(-cc[viol])][:300]:
                    addrow(g['A'][i], g['o'][i], iU[m]); added += 1
            if added == 0:
                break
        log(f'  LP rows {len(rows)} iters {it + 1} slack {-res.fun:.6f} b {b:.6f}')
        return -res.fun, w, b

    def lp_group(self, ns, log=print):
        """one (w, b, a, u) for a GROUP of count vectors: max t, Σa + Σ_X n_X u_X + t ≤ W + 73b for every n in ns
        (W + 73b = 1).  Pair rows exact (all admissible pairs), class rows by cutting planes."""
        from scipy.optimize import linprog
        nE = self.nE; iB = nE; iA = {p: nE + 1 + k for k, p in enumerate(self.K)}
        used = sorted({m for n in ns for m in range(8) if n[m]})
        iU = {m: nE + 4 + k for k, m in enumerate(used)}
        it_ = nE + 4 + len(used); nv = it_ + 1
        rows = []
        for p in self.K:
            g = self.G[('p', p)]
            for i, k in self.pairs[p]:
                rows.append((g['A'][i] + g['A'][k], {iB: float(g['o'][i] + g['o'][k]), iA[p]: -1.0}))
        for m in used:
            g = self.G[('X', m)]
            for i in range(0, g['A'].shape[0], 50):
                rows.append((g['A'][i], {iB: float(g['o'][i]), iU[m]: -1.0}))
        one = sp.csr_matrix(-np.ones((1, nE)))
        for n in ns:
            ex = {iB: -73.0, it_: 1.0}
            for p in self.K:
                ex[iA[p]] = 1.0
            for m in used:
                if n[m]:
                    ex[iU[m]] = float(n[m])
            rows.append((one, ex))
        c = np.zeros(nv); c[it_] = -1
        Aeq = np.zeros((1, nv)); Aeq[0, :nE] = 1; Aeq[0, iB] = 73
        bnds = [(0, None)] * it_ + [(None, None)]
        for itr in range(100):
            Ab = sp.vstack([r[0] for r in rows]).tocsr().astype(float)
            rr = []; cc = []; vv = []
            for ri, r in enumerate(rows):
                for kk, v in r[1].items():
                    rr.append(ri); cc.append(kk - nE); vv.append(v)
            A = sp.hstack([Ab, sp.csr_matrix((vv, (rr, cc)), shape=(len(rows), nv - nE))]).tocsr()
            res = linprog(c, A_ub=A, b_ub=np.zeros(len(rows)), A_eq=Aeq, b_eq=[1], bounds=bnds, method=LP_METHOD)
            x = res.x; w, b = x[:nE], x[iB]
            added = 0
            for m in used:
                g = self.G[('X', m)]
                cst = g['A'] @ w + b * g['o']
                viol = np.nonzero(cst > x[iU[m]] + 1e-9)[0]
                for i in viol[np.argsort(-cst[viol])][:300]:
                    rows.append((g['A'][i], {iB: float(g['o'][i]), iU[m]: -1.0})); added += 1
            if added == 0:
                break
        log(f'  GROUP LP {len(ns)} vectors rows {len(rows)} iters {itr + 1} min slack {x[it_]:.6f}')
        return x[it_], w, b

    # ---------------------------------------------------------------- linear partner bound (no pair lists)
    # For ok trace-{p} x put cost'_p(x) = cost x + Σ_{j ∈ need_p ∩ C x} λ_pj (λ ≥ 0).  If cost'_p ≤ Q_p for all
    # such x, then for an admissible pair (need_p ⊆ C s ∪ C t, so need ∩ C t ⊇ need \ C s):
    #   cost s + cost t ≤ (Q_p − λ(need ∩ C s)) + (Q_p − λ(need ∩ C t)) ≤ 2 Q_p − λ(need_p)   [λ(need∩C s)+λ(need∩C t) ≥ λ(need)]
    # so a_p := 2 Q_p − λ(need_p) satisfies (P).  Row-disjointness is not used.  Lean: one plain closure bound per p.
    def lp_lin(self, n, log=print):
        from scipy.optimize import linprog
        nE = self.nE; iB = nE
        used = [m for m in range(8) if n[m]]
        nb = {p: ag25.bits(self.need[p]) for p in self.K}
        iA = {}; iQ = {}; iL = {}; k = nE + 1
        for p in self.K:
            iA[p] = k; iQ[p] = k + 1; k += 2
            for j in nb[p]:
                iL[(p, j)] = k; k += 1
        iU = {}
        for m in used:
            iU[m] = k; k += 1
        nv = k
        rows = []

        def addrow(Arow, extra):
            rows.append((Arow, extra))
        zero = sp.csr_matrix((1, nE), dtype=np.int64)
        for p in self.K:
            ex = {iQ[p]: 2.0, iA[p]: -1.0}
            for j in nb[p]:
                ex[iL[(p, j)]] = -1.0
            addrow(zero, ex)
        G = {}
        for p in self.K:
            g = self.G[('p', p)]
            G[('p', p)] = g
            for i in range(0, g['A'].shape[0], 50):
                ex = {iB: float(g['o'][i]), iQ[p]: -1.0}
                for j in nb[p]:
                    if g['L'][i] >> j & 1:
                        ex[iL[(p, j)]] = 1.0
                addrow(g['A'][i], ex)
        for m in used:
            g = self.G[('X', m)]
            for i in range(0, g['A'].shape[0], 50):
                addrow(g['A'][i], {iB: float(g['o'][i]), iU[m]: -1.0})
        c = np.zeros(nv); c[:nE] = -1; c[iB] = -73
        for p in self.K:
            c[iA[p]] = 1
        for m in used:
            c[iU[m]] = n[m]
        Aeq = np.zeros((1, nv)); Aeq[0, :nE] = 1; Aeq[0, iB] = 73
        for it in range(100):
            Ab = sp.vstack([r[0] for r in rows]).tocsr().astype(float)
            rr = []; cc = []; vv = []
            for ri, r in enumerate(rows):
                for kk, v in r[1].items():
                    rr.append(ri); cc.append(kk - nE); vv.append(v)
            A = sp.hstack([Ab, sp.csr_matrix((vv, (rr, cc)), shape=(len(rows), nv - nE))]).tocsr()
            res = linprog(c, A_ub=A, b_ub=np.zeros(len(rows)), A_eq=Aeq, b_eq=[1], bounds=[(0, None)] * nv,
                          method=LP_METHOD)
            x = res.x; w, b = x[:nE], x[iB]
            added = 0
            for p in self.K:
                g = self.G[('p', p)]
                lam = np.zeros(30)
                for j in nb[p]:
                    lam[j] = x[iL[(p, j)]]
                lv = np.array([sum(lam[j] for j in nb[p] if L >> j & 1) for L in g['L']]) if it == 0 or True else None
                cst = g['A'] @ w + b * g['o'] + lv
                viol = np.nonzero(cst > x[iQ[p]] + 1e-9)[0]
                for i in viol[np.argsort(-cst[viol])][:300]:
                    ex = {iB: float(g['o'][i]), iQ[p]: -1.0}
                    for j in nb[p]:
                        if g['L'][i] >> j & 1:
                            ex[iL[(p, j)]] = 1.0
                    addrow(g['A'][i], ex); added += 1
            for m in used:
                g = self.G[('X', m)]
                cst = g['A'] @ w + b * g['o']
                viol = np.nonzero(cst > x[iU[m]] + 1e-9)[0]
                for i in viol[np.argsort(-cst[viol])][:300]:
                    addrow(g['A'][i], {iB: float(g['o'][i]), iU[m]: -1.0}); added += 1
            if added == 0:
                break
        lam = {p: {j: x[iL[(p, j)]] for j in nb[p]} for p in self.K}
        log(f'  LIN LP rows {len(rows)} iters {it + 1} slack {-res.fun:.6f} b {b:.6f}')
        return -res.fun, w, b, lam

    def integerize_lin(self, w, b, lam, n):
        for S in [10 ** k * f for k in range(2, 9) for f in (1, 2, 5)]:
            wi = np.floor(S * w + 1e-9).astype(np.int64)
            bi = int(np.floor(S * b + 1e-9))
            li = {p: {j: int(np.floor(S * v + 1e-9)) for j, v in lam[p].items()} for p in self.K}
            a = {}; Q = {}
            for p in self.K:
                g = self.G[('p', p)]
                lv = np.array([sum(li[p][j] for j in li[p] if L >> j & 1) for L in g['L']], dtype=np.int64)
                Q[p] = int((self.costs(('p', p), wi, bi) + lv).max())
                a[p] = 2 * Q[p] - sum(li[p].values())
            _, u = self.caps(wi, bi, n)
            mg = self.margin(wi, bi, a, u, n)
            if mg >= 1:
                return dict(S=S, w=wi, b=bi, a=a, u=u, Q=Q, lam=li, margin=mg)
        return None

    def integerize(self, w, b, n, log=print):
        best = None
        for S in [10 ** k * f for k in range(2, 9) for f in (1, 2, 5)]:
            wi = np.floor(S * w + 1e-9).astype(np.int64)
            bi = int(np.floor(S * b + 1e-9))
            a, u = self.caps(wi, bi, n)
            mg = self.margin(wi, bi, a, u, n)
            if mg >= 1:
                best = dict(S=S, w=wi, b=bi, a=a, u=u, margin=mg)
                break
        return best


# -------------------------------------------------------------------- independent exact verification
def verify_cert(name, cert, log=print):
    """from-definition check of one certificate: every ok set (blocks filtered, re-checked closed), every
    admissible pair by a full scan (not the saved pair list), integer arithmetic only."""
    K = PIECES[name]; KM = sum(1 << p for p in K); H = [p for p in OSET if p not in K]
    W = {tuple(map(int, k.split(','))): int(v) for k, v in cert['w'].items()}
    for (p, j), v in W.items():
        assert v >= 0 and Z[p] >> j & 1 and not (OM >> p & 1 and CO >> j & 1)
    b = int(cert['b']); a = {int(k): int(v) for k, v in cert['a'].items()}
    u = {int(k): int(v) for k, v in cert['u'].items()}          # key = row mask of the class X ⊆ H
    n = {int(k): int(v) for k, v in cert['n'].items()}          # count of T i equal to mask
    rowW = [[W.get((p, j), 0) for j in range(30)] for p in range(25)]

    def cost(P, L):
        Lb = ag25.bits(L)
        return sum(rowW[p][j] for p in ag25.bits(P) for j in Lb) + b * pc(P & ~OM)
    ok = [(P, L) for P, L in ag25.blocks() if 5 <= pc(P) <= 9 and L and 4 * pc(P) + 3 * pc(L) <= 51]
    assert all(C(P) == L and closed(P, L) for P, L in ok)
    worstU = {}
    trace = {p: [] for p in K}
    for P, L in ok:
        if not P & KM:
            X = P & OM
            c = cost(P, L)
            if X in n:
                assert c <= u[X], ('U fails', P, L, c, u[X])
            worstU[X] = max(worstU.get(X, 0), c)
        elif P & OM in [1 << p for p in K]:
            trace[(P & OM).bit_length() - 1].append((P, L, cost(P, L)))
    npairs = {}
    for p in K:
        need = Z[p] & ~CO
        Lst = trace[p]
        R = np.array([x[0] for x in Lst], dtype=np.int64); Lc = np.array([x[1] for x in Lst], dtype=np.int64)
        cs = np.array([x[2] for x in Lst], dtype=np.int64)
        mx = -1; cnt = 0
        for s0 in range(0, len(R), 500):
            okm = ((R[s0:s0 + 500, None] & R[None, :]) == (1 << p)) & \
                  (((Lc[s0:s0 + 500, None] | Lc[None, :]) & need) == need)
            cnt += int(okm.sum())
            v = np.where(okm, cs[s0:s0 + 500, None] + cs[None, :], -1)
            mx = max(mx, int(v.max()))
        assert mx <= a[p], ('P fails', p, mx, a[p])
        npairs[p] = cnt // 2
    rhs = sum(W.values()) + 73 * b
    lhs = sum(a[p] for p in K) + sum(n[X] * u[X] for X in n)
    assert sum(n.values()) == 7 and all(X & ~sum(1 << h for h in H) == 0 for X in n)
    assert lhs < rhs, ('M fails', lhs, rhs)
    return dict(margin=rhs - lhs, rhs=rhs, npairs=npairs)


def save(name, idx, d):
    os.makedirs(os.path.join(OUT, name), exist_ok=True)
    json.dump(d, open(os.path.join(OUT, name, f'case{idx:02d}.json'), 'w'), indent=0)


def cmd_run(args):
    t0 = time.time()
    Pc = Piece(args.piece)
    print(args.piece, 'K', Pc.K, 'H', Pc.H, 'ok', len(Pc.ok), 'E', Pc.nE,
          {str(k): len(v) for k, v in Pc.groups.items()}, 'pairs', {p: len(v) for p, v in Pc.pairs.items()},
          'cases', len(Pc.cases), f'{time.time() - t0:.0f}s', flush=True)
    sel = range(len(Pc.cases)) if not args.cases else [int(x) for x in args.cases.split(',')]
    for ci in sel:
        n = Pc.cases[ci]
        e = Pc.easy_cell(n)
        nmask = {str(Pc.Xs[m]): n[m] for m in range(8) if n[m]}
        if e is not None:
            w = np.zeros(Pc.nE, dtype=np.int64); w[e] = 1
            a, u = Pc.caps(w, 0, n)
            mg = Pc.margin(w, 0, a, u, n)
            cert = dict(kind='easy', n=nmask, w={f'{Pc.E[e][0]},{Pc.E[e][1]}': 1}, b=0,
                        a={str(p): a[p] for p in Pc.K}, u={str(Pc.Xs[m]): u[m] for m in u}, margin=mg)
            print(f'case {ci} n={n} EASY cell {Pc.E[e]} margin {mg}', flush=True)
            save(args.piece, ci, cert)
            continue
        t1 = time.time()
        if args.lin:
            slack, w, b, lam = Pc.lp_lin(n, log=lambda s: print(s, flush=True))
            r = Pc.integerize_lin(w, b, lam, n)
            if r is None:
                print(f'case {ci} n={n} LIN LP slack {slack:.6f}: NO integer certificate', flush=True)
                save(args.piece + '_lin', ci, dict(kind='fail', n=nmask, lp=slack)); continue
            cert = dict(kind='lp', route='lin', n=nmask, lp=slack, S=r['S'],
                        w={f'{Pc.E[k][0]},{Pc.E[k][1]}': int(r['w'][k]) for k in range(Pc.nE) if r['w'][k]},
                        b=r['b'], a={str(p): r['a'][p] for p in Pc.K}, Q={str(p): r['Q'][p] for p in Pc.K},
                        lam={str(p): {str(j): v for j, v in r['lam'][p].items() if v} for p in Pc.K},
                        u={str(Pc.Xs[m]): r['u'][m] for m in r['u']},
                        margin=r['margin'], total=int(r['w'].sum()) + 73 * r['b'])
            print(f'case {ci} n={n} LIN LP {slack:.6f} -> S {r["S"]} margin {r["margin"]} / total {cert["total"]} '
                  f'(norm {r["margin"] / cert["total"]:.6f}) {time.time() - t1:.0f}s', flush=True)
            save(args.piece + '_lin', ci, cert)
            continue
        slack, w, b = Pc.lp(n, b0=args.b0, log=lambda s: print(s, flush=True))
        r = Pc.integerize(w, b, n)
        if r is None:
            print(f'case {ci} n={n} OPEN LP slack {slack:.6f}: NO integer certificate (slack ≤ 0?)', flush=True)
            save(args.piece + ('_b0' if args.b0 else ''), ci, dict(kind='fail', n=nmask, lp=slack))
            continue
        cert = dict(kind='lp', n=nmask, lp=slack, S=r['S'],
                    w={f'{Pc.E[k][0]},{Pc.E[k][1]}': int(r['w'][k]) for k in range(Pc.nE) if r['w'][k]},
                    b=r['b'], a={str(p): r['a'][p] for p in Pc.K}, u={str(Pc.Xs[m]): r['u'][m] for m in r['u']},
                    margin=r['margin'], total=int(r['w'].sum()) + 73 * r['b'])
        print(f'case {ci} n={n} OPEN LP {slack:.6f} -> S {r["S"]} margin {r["margin"]} / total {cert["total"]} '
              f'(norm {r["margin"] / cert["total"]:.6f}) nz {len(cert["w"])} b {r["b"]} {time.time() - t1:.0f}s',
              flush=True)
        save(args.piece + ('_b0' if args.b0 else ''), ci, cert)


def cmd_group(args):
    """shared-table test: one (w, b) for groups of open vectors (fewer partner tables for the Lean side)"""
    Pc = Piece(args.piece)
    opn = [i for i, n in enumerate(Pc.cases) if Pc.easy_cell(n) is None]
    groups = [opn] if not args.cases else [[int(x) for x in g.split('+')] for g in args.cases.split(',')]
    for gi in groups:
        t, w, b = Pc.lp_group([Pc.cases[i] for i in gi], log=lambda s: print(s, flush=True))
        print(args.piece, 'group', gi, 'LP min slack', round(t, 6), flush=True)


def cmd_verify(args):
    d = os.path.join(OUT, args.piece)
    for f in sorted(os.listdir(d)):
        cert = json.load(open(os.path.join(d, f)))
        if cert['kind'] == 'fail':
            print(f, 'FAIL (no certificate)'); continue
        t0 = time.time()
        r = verify_cert(args.piece.split('_')[0], cert)
        print(f, cert['kind'], 'VERIFIED margin', r['margin'], 'of', r['rhs'], 'pairs', r['npairs'],
              f'{time.time() - t0:.0f}s', flush=True)


# -------------------------------------------------------------------- Lean sizing: closure DFS simulation
def dfs_count(rowW, b, cap_fn, forced_in, closure_out, free_rows, nodecap=20_000_000):
    """gen_closure-style include/exclude DFS (the AG25C.dfs shape) over free_rows in the given order;
    forced_in rows are in V, closure_out rows are out but stay closure rows (their masks prune).
    cost V = Σ_{i∈V, j∈cols V} w + b·#(V \\ O).  cap_fn(E) = cap valid for every closed V below the node
    (must be monotone: E only shrinks).  Bound = Σ_{j∈E}(S_j + R_j) + b·(#nonO in + #nonO undecided).
    Every closed V with C V ≠ ∅ (no ok filter) is reached.  Returns (nodes, leaves over the cap)."""
    nfree = len(free_rows)
    suf = [[0] * 30 for _ in range(nfree + 1)]
    for k in range(nfree - 1, -1, -1):
        r = free_rows[k]
        suf[k] = [suf[k + 1][j] + rowW[r][j] for j in range(30)]
    nonO_rest = [sum(1 for r in free_rows[k:] if not OM >> r & 1) for k in range(nfree + 1)]
    E0 = F30
    S0 = [0] * 30
    for r in forced_in:
        E0 &= Z[r]
        S0 = [S0[j] + rowW[r][j] for j in range(30)]
    nin0 = sum(1 for r in forced_in if not OM >> r & 1)
    Xl0 = [Z[r] for r in closure_out]
    nodes = 0
    exc = []
    if not E0 or any(E0 & x == E0 for x in Xl0):
        return 0, []

    def rec(k, E, S, nin, V, Xl):
        nonlocal nodes
        nodes += 1
        if nodes > nodecap:
            raise RuntimeError('nodecap')
        cap = cap_fn(E)
        ub = sum(S[j] + suf[k][j] for j in range(30) if E >> j & 1) + b * (nin + nonO_rest[k])
        if ub <= cap:
            return
        if k == nfree:
            exc.append((V, E, sum(S[j] for j in range(30) if E >> j & 1) + b * nin))
            return
        r = free_rows[k]
        E1 = E & Z[r]
        if E1 and not any(E1 & x == E1 for x in Xl):           # include r
            rec(k + 1, E1, [S[j] + rowW[r][j] for j in range(30)], nin + (0 if OM >> r & 1 else 1), V | 1 << r, Xl)
        if E & Z[r] != E:                                        # exclude r (else closure forces r in)
            rec(k + 1, E, S, nin, V, Xl + [Z[r]])
    rec(0, E0, S0, nin0, sum(1 << r for r in forced_in), Xl0)
    return nodes, exc


def dfs_multi(tabs, cap_fns, forced_in, closure_out, free_rows, nodecap=20_000_000):
    """multi-table version (mc_gen shape): one include/exclude DFS, tables k = (rowW_k, b_k); a node is pruned
    iff EVERY table's bound is ≤ its cap.  Returns (nodes, per-table list of over-cap leaves)."""
    nt = len(tabs)
    Wt = np.array([[[t[0][r][j] for j in range(30)] + [0 if OM >> r & 1 else t[1]] for r in range(25)]
                   for t in tabs], dtype=np.int64)            # nt × 25 × 31 (field 30 = b term)
    nfree = len(free_rows)
    suf = np.zeros((nfree + 1, nt, 31), dtype=np.int64)
    for k in range(nfree - 1, -1, -1):
        suf[k] = suf[k + 1] + Wt[:, free_rows[k], :]
    E0 = F30
    S0 = np.zeros((nt, 31), dtype=np.int64)
    for r in forced_in:
        E0 &= Z[r]; S0 += Wt[:, r, :]
    Xl0 = [Z[r] for r in closure_out]
    nodes = 0
    exc = [[] for _ in range(nt)]
    if not E0 or any(E0 & x == E0 for x in Xl0):
        return 0, exc
    ev = lambda E: np.array([(E >> j) & 1 for j in range(30)] + [1], dtype=np.int64)

    def rec(k, E, S, V, Xl):
        nonlocal nodes
        nodes += 1
        if nodes > nodecap:
            raise RuntimeError('nodecap')
        caps = np.array([f(E) for f in cap_fns], dtype=np.int64)
        e = ev(E)
        ub = (S + suf[k]) @ e
        if (ub <= caps).all():
            return
        if k == nfree:
            c = S @ e
            for t in np.nonzero(c > caps)[0]:
                exc[t].append((V, E, int(c[t])))
            return
        r = free_rows[k]
        E1 = E & Z[r]
        if E1 and not any(E1 & x == E1 for x in Xl):
            rec(k + 1, E1, S + Wt[:, r, :], V | 1 << r, Xl)
        if E & Z[r] != E:
            rec(k + 1, E, S, V, Xl + [Z[r]])
    rec(0, E0, S0, sum(1 << r for r in forced_in), Xl0)
    return nodes, exc


VARIANTS = ('g',)   # 'h1' / 'h2' (single / pair column partner bounds) were tried: every s is an exception


def cmd_multi(args):
    """Lean sizing for ONE file per piece: per class X one multi-table DFS over all open T vectors using X,
    per p one multi-table outer pair DFS + one multi-table g DFS (+ threshold route)."""
    name = args.piece; K = PIECES[name]
    d = os.path.join(OUT, name)
    allb = ag25.blocks()
    certs = []
    for f in sorted(x for x in os.listdir(d) if x.endswith('.json')):
        c = json.load(open(os.path.join(d, f)))
        if c['kind'] == 'lp':
            certs.append((f, c))
    tabs = []
    for f, c in certs:
        W = {tuple(map(int, k.split(','))): int(v) for k, v in c['w'].items()}
        tabs.append(([[W.get((p, j), 0) for j in range(30)] for p in range(25)], int(c['b'])))
    rw = [sum(sum(t[0][r]) / max(1, sum(map(sum, t[0]))) for t in tabs) for r in range(25)]
    free = sorted([r for r in range(25) if not OM >> r & 1], key=lambda r: -rw[r])
    rep = {}; tot = 0
    Xall = sorted({int(X) for f, c in certs for X in c['n']})
    for X in Xall:
        idx = [i for i, (f, c) in enumerate(certs) if str(X) in c['n']]
        caps = [int(certs[i][1]['u'][str(X)]) for i in idx]
        t0 = time.time()
        nodes, exc = dfs_multi([tabs[i] for i in idx], [(lambda E, v=v: v) for v in caps],
                               [r for r in OSET if X >> r & 1], [r for r in OSET if not X >> r & 1], free)
        bad = sum(1 for l in exc for V, E, c in l if isok(V, E))
        assert bad == 0
        rep['U' + (''.join(str(x) + ',' for x in ag25.bits(X)) or '-')] = dict(tables=len(idx), nodes=nodes,
                                                                             exc_nonok=sum(map(len, exc)))
        tot += nodes
        print(name, 'U', ag25.bits(X), len(idx), 'tables', nodes, 'nodes', sum(map(len, exc)), 'nonok exc',
              f'{time.time() - t0:.0f}s', flush=True)
    for p in K:
        need = Z[p] & ~CO
        nbits = ag25.bits(need); nb = len(nbits)
        pos = {j: k for k, j in enumerate(nbits)}
        sub = lambda m: sum(1 << pos[j] for j in nbits if m >> j & 1)
        gs = []; aps = []; ths = []
        trs = [(P, L) for P, L in allb if P & OM == 1 << p and isok(P, L)]
        for (f, c), (rowW, b) in zip(certs, tabs):
            g = [-1] * (1 << nb); mx = 0
            for P, L in trs:
                cc = sum(rowW[q][j] for q in ag25.bits(P) for j in ag25.bits(L)) + b * pc(P & ~OM)
                k = sub(L & need); g[k] = max(g[k], cc); mx = max(mx, cc)
            for bit in range(nb):
                for m in range(1 << nb):
                    if not m >> bit & 1 and g[m | 1 << bit] > g[m]:
                        g[m] = g[m | 1 << bit]
            gs.append(g); aps.append(int(c['a'][str(p)])); ths.append(int(c['a'][str(p)]) - mx)
        t0 = time.time()
        res = {}
        for var in VARIANTS:
            def bnd(g, R, var=var):
                m = sub(R)
                if var == 'g' or m == 0:
                    return max(g[m], 0)
                bs = [1 << x for x in range(nb) if m >> x & 1]
                if var == 'h1' or len(bs) == 1:
                    return max(min(g[x] for x in bs), 0)
                return max(min(g[x | y] for x in bs for y in bs if x < y), 0)
            n1, e1 = dfs_multi(tabs, [(lambda E, g=g, a=a: a - bnd(g, need & ~E)) for g, a in zip(gs, aps)],
                               [p], [r for r in OSET if r != p], free)
            e1ok = [(V, E, c) for l in e1 for V, E, c in l if isok(V, E)]
            n2, e2 = dfs_multi(tabs, [(lambda E, g=g: bnd(g, need & E)) for g in gs],
                               [p], [r for r in OSET if r != p], free)
            assert not any(isok(V, E) for l in e2 for V, E, c in l)
            # explicit partner DFS for each ok outer exception (rows of s \ {p} out, columns ⊇ need \ C s)
            inner = 0
            for ti, l in enumerate(e1):
                for V, E, c in l:
                    if not isok(V, E):
                        continue
                    req = need & ~E; capt = aps[ti] - c
                    nI, eI = dfs_multi([tabs[ti]], [lambda E2, req=req, capt=capt: capt if (E2 & req) == req else 10**12],
                                       [p], [r for r in OSET if r != p] + [r for r in ag25.bits(V) if r != p],
                                       [r for r in free if not V >> r & 1])
                    bad = [x for x in eI[0] if isok(x[0], x[1]) and (x[1] & req) == req]
                    assert not bad, ('pair violation', V, bad[:3])
                    inner += nI
            res[var] = dict(outer=n1, outer_exc_ok=len(e1ok), outer_exc_nonok=sum(map(len, e1)) - len(e1ok),
                            inner=inner, bnd=n2, bnd_exc_nonok=sum(map(len, e2)))
        rep[f'P{p}'] = res
        tot += res['g']['outer'] + res['g']['bnd'] + res['g']['inner']
        print(name, 'P', p, json.dumps(res), f'{time.time() - t0:.0f}s', flush=True)
    print(name, 'TOTAL (U + g-variant outer + bnd + inner)', tot, json.dumps(rep), flush=True)


def cmd_cov(args):
    r"""Lean sizing for the coverage route (no partner table).  Fact: in an admissible pair need_p ⊆ C s ∪ C t
    (|need_p| = 15), so the member with the larger coverage c(x) = |need_p ∩ C x| has c ≥ 8.
    (1) listing DFS: every closed trace-{p} s with c(s) ≥ 8 (prune |need ∩ E| < 8; weight-free, shared by all
        tables) is in an explicit list L_p (by column mask);
    (2) per s ∈ L_p (ok ones): one multi-table DFS over partners t (p in, O \ {p} and s \ {p} out as closure rows,
        prune when E ⊉ need \ C s), caps a_k − cost_k(s).
    Then cost s + cost t ≤ a_p for every admissible pair (apply (2) to the member with c ≥ 8)."""
    name = args.piece; K = PIECES[name]
    d = os.path.join(OUT, name)
    certs = [json.load(open(os.path.join(d, f))) for f in sorted(os.listdir(d)) if f.endswith('.json')]
    certs = [c for c in certs if c['kind'] == 'lp']
    tabs = []
    for c in certs:
        W = {tuple(map(int, k.split(','))): int(v) for k, v in c['w'].items()}
        tabs.append(([[W.get((p, j), 0) for j in range(30)] for p in range(25)], int(c['b'])))
    rw = [sum(sum(t[0][r]) / max(1, sum(map(sum, t[0]))) for t in tabs) for r in range(25)]
    free = sorted([r for r in range(25) if not OM >> r & 1], key=lambda r: -rw[r])
    tot = 0
    for p in K:
        need = Z[p] & ~CO
        t0 = time.time()
        # (1) listing DFS (weights irrelevant: a zero table, cap −1 forces full enumeration below the prune)
        zt = ([[0] * 30 for _ in range(25)], 0)
        nL, eL = dfs_multi([zt], [lambda E: (-1 if pc(E & need) >= 8 else 10 ** 12)], [p],
                           [r for r in OSET if r != p], free)
        Ls = [(V, E) for V, E, c in eL[0]]
        Lok = [(V, E) for V, E in Ls if isok(V, E)]
        inner = 0; worst = 0
        for V, E in Lok:
            req = need & ~E
            cs = [sum(t[0][q][j] for q in ag25.bits(V) for j in ag25.bits(E)) + t[1] * pc(V & ~OM) for t in tabs]
            caps = [int(c['a'][str(p)]) - x for c, x in zip(certs, cs)]
            nI, eI = dfs_multi(tabs, [(lambda E2, cp=cp, req=req: cp if (E2 & req) == req else 10 ** 12) for cp in caps],
                               [p], [r for r in OSET if r != p] + [r for r in ag25.bits(V) if r != p],
                               [r for r in free if not V >> r & 1])
            bad = [x for l in eI for x in l if isok(x[0], x[1]) and (x[1] & req) == req]
            assert not bad, ('pair bound violated', V, bad[:2])
            inner += nI; worst = max(worst, nI)
        tot += nL + inner
        print(name, 'p', p, 'listing nodes', nL, 'list (all closed / ok)', len(Ls), len(Lok), 'partner DFS nodes', inner,
              'max', worst, f'{time.time() - t0:.0f}s', flush=True)
    print(name, 'COV pair-part TOTAL nodes', tot, flush=True)


def isok(V, E):
    return 5 <= pc(V) <= 9 and 4 * pc(V) + 3 * pc(E) <= 51


def sizing(name, cert, allb):
    K = PIECES[name]
    W = {tuple(map(int, k.split(','))): int(v) for k, v in cert['w'].items()}
    rowW = [[W.get((p, j), 0) for j in range(30)] for p in range(25)]
    b = int(cert['b'])
    rw = [sum(rowW[r]) + b * (0 if OM >> r & 1 else 1) for r in range(25)]
    free = sorted([r for r in range(25) if not OM >> r & 1], key=lambda r: -rw[r])
    rep = {}
    # (U) one DFS per used class X: X forced in, K ∪ (H \ X) out as closure rows, constant cap u_X
    for Xs in cert['n']:
        X = int(Xs); cap = int(cert['u'][Xs])
        nodes, exc = dfs_count(rowW, b, lambda E: cap, [r for r in OSET if X >> r & 1],
                               [r for r in OSET if not X >> r & 1], free)
        nonok = sum(1 for V, E, c in exc if not isok(V, E))
        assert nonok == len(exc), 'an ok set over u_X: certificate wrong'
        rep['U' + ''.join(str(x) for x in ag25.bits(X)) or 'U-'] = dict(nodes=nodes, exc_nonok=len(exc))
    # (P) per p ∈ K
    for p in K:
        need = Z[p] & ~CO
        nbits = ag25.bits(need)
        pos = {j: k for k, j in enumerate(nbits)}
        sub = lambda m: sum(1 << pos[j] for j in nbits if m >> j & 1)
        nb = len(nbits)
        g = [-1] * (1 << nb)
        tr = []
        for P, L in allb:
            if P & OM == 1 << p and isok(P, L):
                c = sum(rowW[q][j] for q in ag25.bits(P) for j in ag25.bits(L)) + b * pc(P & ~OM)
                tr.append(c)
                k = sub(L & need)
                g[k] = max(g[k], c)
        for bit in range(nb):                       # superset max: g(R) = max cost over ok t, need ∩ C t ⊇ R
            for m in range(1 << nb):
                if not m >> bit & 1 and g[m | 1 << bit] > g[m]:
                    g[m] = g[m | 1 << bit]
        gg = lambda R: max(g[sub(R)], 0)
        ap = int(cert['a'][str(p)]); Mp = max(tr)
        nL = sum(1 for c in tr if c > ap - Mp)
        # outer DFS on s: prune when UB(s) + g(need \ E) ≤ a_p (g = best partner, row-disjointness ignored)
        n1, e1 = dfs_count(rowW, b, lambda E: ap - gg(need & ~E), [p], [r for r in OSET if r != p], free)
        e1ok = [x for x in e1 if isok(x[0], x[1])]
        # g-table DFS on t: cost t ≤ g(need ∩ C t), prune when UB ≤ g(need ∩ E)
        n2, e2 = dfs_count(rowW, b, lambda E: gg(need & E), [p], [r for r in OSET if r != p], free)
        e2ok = [x for x in e2 if isok(x[0], x[1])]
        assert not e2ok
        nz = len(set(g))
        # threshold-list route: ClosureExc DFS with cap θ = a_p − M_p (exceptions = the list L_p), then explicit
        # checks of the listed pairs with cost s + cost t > a_p (all must be non-admissible)
        th = ap - Mp
        n3, e3 = dfs_count(rowW, b, lambda E: th, [p], [r for r in OSET if r != p], free)
        cs = sorted((x[2] for x in e3), reverse=True)
        import bisect
        asc = sorted(cs)
        cand = sum(len(asc) - bisect.bisect_right(asc, ap - c) for c in cs) // 2
        rep_thr = dict(thr_nodes=n3, thr_list=len(e3), thr_cand_pairs=cand)
        rep[f'P{p}'] = dict(a=ap, maxsingle=Mp, ratio=round(ap / (2 * Mp), 4), list_thr=nL, ntrace=len(tr),
                            outer_nodes=n1, outer_exc_ok=len(e1ok), outer_exc_all=len(e1),
                            g_nodes=n2, g_exc_nonok=len(e2), g_distinct=nz, **rep_thr)
    return rep


def cmd_dfs(args):
    name = args.piece
    d = os.path.join(OUT, name)
    allb = ag25.blocks()
    files = sorted(f for f in os.listdir(d) if f.endswith('.json'))
    if args.cases:
        files = [f'case{int(x):02d}.json' for x in args.cases.split(',')]
    for f in files:
        cert = json.load(open(os.path.join(d, f)))
        if cert['kind'] != 'lp':
            continue
        t0 = time.time()
        rep = sizing(name, cert, allb)
        tot = sum(v['nodes'] for k, v in rep.items() if k[0] == 'U') + \
            sum(v['outer_nodes'] + v['g_nodes'] for k, v in rep.items() if k[0] == 'P')
        print(f, 'total_nodes', tot, json.dumps(rep), f'{time.time() - t0:.0f}s', flush=True)


def main():
    global LP_METHOD
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['run', 'verify', 'dfs', 'multi', 'group', 'cov'])
    ap.add_argument('piece')
    ap.add_argument('--cases', default='')
    ap.add_argument('--b0', action='store_true')
    ap.add_argument('--lp-method', default='highs-ipm', help='scipy linprog method (default highs-ipm; highs = old dual simplex)')
    ap.add_argument('--lin', action='store_true', help='linear partner bound route (a_p = 2Q_p − λ(need_p))')
    args = ap.parse_args()
    LP_METHOD = args.lp_method
    {'run': cmd_run, 'verify': cmd_verify, 'dfs': cmd_dfs, 'multi': cmd_multi, 'group': cmd_group, 'cov': cmd_cov}[args.cmd](args)


if __name__ == '__main__':
    main()

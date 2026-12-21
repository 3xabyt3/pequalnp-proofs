"""cx_lp.py — residual cover LP for one slot-t0 option group of a parsed cover statement (coverx_cut; python3 -I).

Primal (relaxation of the statement for fixed B, F-branch f, slot t0 restricted to an option group G):
  x_b >= 0 on the 360,905 maximal blocks (= how many free slots use block b), minimise sum x;
  every zero cell outside the fixed boxes (a, box B, box f) covered >= 1; every row / column >= 3 - (fixed boxes on it);
  for each constrained slot t != t0 (pin and/or recognised conditions) sum_{b ok for t} x_b >= 1 (dropped when the F set
  itself could be slot t); sum_{b in G} x_b >= 1 (dropped when f is in G, i.e. f could be slot t0 itself).
  The statement needs an integer solution of value <= K (K = 12 slots, 11 when one slot is the fixed F box).
Dual: y >= 0 on those rows with every block load <= 1; LB = rhs.y / max(1, max load) is a certified lower bound for
ANY y >= 0 (scaling).  LB > K closes the group.  Solved by constraint generation (active block rows) warm-started from
the F-branch root LP's active set; early stop as soon as LB > target (default K + 0.05).
"""
import os, sys, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]; sys.path.insert(0, HERE)
import ag25 as g  # noqa: E402
import cx_parse as CP  # noqa: E402

INC = os.path.join(os.path.dirname(HERE), 'pipeline', 'data', 'inc750.npz')
METHOD = os.environ.get('CX_METHOD', 'highs-ipm'); _inc750 = lambda bl: sp.csr_matrix(((np.array([p for p, l in bl], dtype=np.int64)[:, None] >> np.arange(25) & 1).astype(np.int8)[:, :, None] * (np.array([l for p, l in bl], dtype=np.int64)[:, None] >> np.arange(30) & 1).astype(np.int8)[:, None, :]).reshape(len(bl), 750)).astype(np.int32)
_BASE = {}


def base():
    """blocks, rows / cols masks as arrays, incidence (blocks x 750 cells), cached per process"""
    if not _BASE:
        bl = g.blocks()
        P = np.array([p for p, l in bl], dtype=np.int64); L = np.array([l for p, l in bl], dtype=np.int64)
        _BASE.update(bl=bl, P=P, L=L, inc=(sp.load_npz(INC) if os.path.exists(INC) else _inc750(bl)).tocsc(),
                     idx={b: k for k, b in enumerate(bl)},
                     pcP=np.array([bin(p).count('1') for p in P]), pcL=np.array([bin(l).count('1') for l in L]))
    return _BASE


def slot_mask(spec, t):
    """boolean vector over blocks: block allowed in slot t by the recognised conditions (vectorised slot_ok)"""
    B = base(); P, L = B['P'], B['L']
    ok = np.ones(len(P), bool)
    if t < len(spec['pins']):
        i, j = spec['pins'][t]
        ok &= ((P >> i) & 1).astype(bool) & ((L >> j) & 1).astype(bool)
    for kind, op, n, neg in spec['slot'].get(t, []):
        if kind == 'card':
            v = CP.CMP[op](B['pcP'], n)
        elif kind == 'area':
            v = CP.CMP[op](B['pcP'] * B['pcL'], n)
        elif kind == 'row':
            v = ((P >> n) & 1).astype(bool)
        elif kind == 'eq':
            v = P == n
        ok &= (~v) if neg else v
    return ok


def constrained(spec, t):
    return t < len(spec['pins']) or bool(spec['slot'].get(t))


def options(spec, t0):
    """block indices allowed in slot t0, sorted by the (sorted) row tuple"""
    B = base()
    ix = np.nonzero(slot_mask(spec, t0))[0]
    return sorted(ix.tolist(), key=lambda k: g.bits(int(B['P'][k])))


def fbranches(spec):
    """branches (f, tstar): no F conjunct -> [(None, None)]; else for every F set f with a closed box, the slot t* that
    holds it: each constrained slot whose conditions box(f) meets, plus None = an unconstrained slot (if any).
    The statement's solution lies in at least one branch; an F set without a closed box gives no branch at all."""
    if spec['F'] is None:
        return [(None, None)]
    out = []
    free = any(not constrained(spec, t) for t in range(spec['nslot']))
    for f in spec['flists'][spec['F']]:
        fb = (f, g.cols(f))
        if fb[1] == 0 or g.rows(fb[1]) != f:
            continue
        for t in range(spec['nslot']):
            if constrained(spec, t) and CP.slot_ok(spec, t, fb):
                out.append((f, t))
        if free:
            out.append((f, None))
    return out


def branch_opts(spec, t0, br, opts):
    """options of slot t0 that branch br can hold: all, or only f itself when t* = t0"""
    f, ts = br
    if f is not None and ts == t0:
        k = base()['idx'].get((f, g.cols(f)))
        return [o for o in opts if o == k]
    return list(opts)


def br_txt(br):
    f, ts = br
    if f is None:
        return 'no F'
    return 'F=%s in %s' % (g.bits(f), 'a free slot' if ts is None else 'R %d' % ts)


class Model:
    def __init__(self, spec, t0, br=(None, None)):
        B = base(); P, L = B['P'], B['L']
        f, ts = br
        self.spec, self.t0, self.f, self.ts, self.br = spec, t0, f, ts, br
        fixed = [spec['a'], spec['b']]
        self.void = None
        self.fidx = None
        if f is not None:
            fb = (f, g.cols(f))
            if fb[1] == 0 or g.rows(fb[1]) != f:
                self.void = 'F set %s is not a closed row set' % g.bits(f)
                return
            fixed.append(fb)
            self.fidx = B['idx'].get(fb)
        self.K = spec['nslot'] - (f is not None)
        cov = set().union(*[g.cells(b) for b in fixed])
        self.U = [q for q in g.ZEROS if q not in cov]
        rdeg = [sum(b[0] >> i & 1 for b in fixed) for i in range(25)]
        cdeg = [sum(b[1] >> j & 1 for b in fixed) for j in range(30)]
        self.rneed = [(i, spec['deg'] - rdeg[i]) for i in range(25) if spec['deg'] - rdeg[i] > 0]
        self.cneed = [(j, spec['deg'] - cdeg[j]) for j in range(30) if spec['deg'] - cdeg[j] > 0]
        cols, rhs, self.names = [], [], []
        cols.append(B['inc'][:, self.U]); rhs += [1.0] * len(self.U); self.names += ['c%d' % q for q in self.U]
        if self.rneed:
            cols.append(sp.csc_matrix(np.stack([((P >> i) & 1) for i, _ in self.rneed], 1).astype(float)))
            rhs += [float(n) for _, n in self.rneed]; self.names += ['r%d' % i for i, _ in self.rneed]
        if self.cneed:
            cols.append(sp.csc_matrix(np.stack([((L >> j) & 1) for j, _ in self.cneed], 1).astype(float)))
            rhs += [float(n) for _, n in self.cneed]; self.names += ['l%d' % j for j, _ in self.cneed]
        # slot classes (t != t0, constrained, F set cannot be slot t); identical classes merged with multiplicity
        cls = {}
        for t in range(spec['nslot']):
            if t == t0 or not constrained(spec, t) or (f is not None and t == ts):
                continue
            m = slot_mask(spec, t)
            key = m.tobytes()
            if key in cls:
                cls[key][1] += 1; cls[key][2].append(t)
            else:
                cls[key] = [m, 1, [t]]
        for m, mult, ts in cls.values():
            cols.append(sp.csc_matrix(m.astype(float)[:, None])); rhs.append(float(mult))
            self.names.append('s' + ','.join(map(str, ts)))
        self.A = sp.hstack(cols).tocsr()
        self.rhs = np.array(rhs)
        self.n = len(rhs)
        self.act0 = None

    def gcol(self, G):
        """group row indicator (None: no group row; branch t* = t0 means slot t0 IS the fixed F box)"""
        if G is None or (self.f is not None and self.ts == self.t0):
            return None
        v = np.zeros(self.A.shape[0]); v[list(G)] = 1.0
        return v

    def bound(self, y, gv):
        """certified LB of y (full vector incl. the group variable when gv is not None)"""
        yb = y[:self.n]
        load = self.A @ yb
        if gv is not None:
            load = load + gv * y[self.n]
        m = float(load.max())
        val = float(self.rhs @ yb) + (float(y[self.n]) if gv is not None else 0.0)
        return val / max(1.0, m), m, load

    def solve(self, G=None, target=None, rounds=25, add=3000, act=None):
        """dual constraint generation; returns dict(lb, y (scaled, certified), exact (LP optimum when converged), …)"""
        t0 = time.time()
        gv = self.gcol(G)
        nv = self.n + (gv is not None)
        c = -np.concatenate([self.rhs, [1.0] if gv is not None else []])
        if act is None:
            act = set(self.act0) if self.act0 is not None else set()
        else:
            act = set(act)
        if not act:
            sz = np.asarray(self.A.sum(1)).ravel()
            act |= set(np.argsort(-sz)[:3000].tolist())
        if G is not None:
            act |= set(G)
        ub = float(self.K + 2)
        best = (-1.0, None); exact = None; it = 0
        while True:
            it += 1
            Ai = np.array(sorted(act))
            Am = self.A[Ai]
            if gv is not None:
                Am = sp.hstack([Am, sp.csr_matrix(gv[Ai][:, None])]).tocsr()
            res = linprog(c, A_ub=Am, b_ub=np.ones(len(Ai)), bounds=(0, ub), method=METHOD)
            if res.status != 0:
                break
            y = np.maximum(res.x, 0)
            lb, m, load = self.bound(y, gv)
            if lb > best[0]:
                best = (lb, y / max(1.0, m))
            if m <= 1 + 1e-9:
                exact = -float(res.fun); break
            if (target is not None and best[0] > target) or it >= rounds:
                break
            viol = np.nonzero(load > 1 + 1e-9)[0]
            act.update(viol[np.argsort(-load[viol])][:add].tolist())
        return {'lb': best[0], 'y': best[1], 'exact': exact, 'rounds': it, 'act': len(act), 'sec': time.time() - t0,
                'actset': act, 'grow': gv is not None}

    def root(self, G=None, tight=1e-3):
        """exact LP with the group row over ALL options of the branch (= the slot-t0 class row)"""
        r = self.solve(G, target=None, rounds=40)
        _, _, load = self.bound(r['y'], self.gcol(G))
        self.act_all = r['actset']
        self.act0 = set(np.nonzero(load >= 1 - tight)[0].tolist())
        self.y0 = r['y']
        return r


def credit_map(models):
    """bi -> [(bj, grow_ok)]: a certificate of branch bi also bounds branch bj when both fix the same F set and bj's
    rows contain bi's (y extended by zeros: same loads, same objective). grow_ok: bj keeps a group row (a certificate
    that uses the group row only transfers to such bj; a root certificate transfers to every bj listed)."""
    out = {}
    for i, Mi in models.items():
        si = set(Mi.names)
        out[i] = [(j, not (Mj.f is not None and Mj.ts == Mj.t0)) for j, Mj in models.items()
                  if Mj.f == Mi.f and si <= set(Mj.names)]
    return out


def check_cert(model, G, yidx, yval, grow=True):
    """re-check a stored certificate: returns the certified bound (float); grow=False: a root certificate (no group
    row, the slot-t0 class row instead) that bounds every option of the branch"""
    gv = model.gcol(G) if grow else None
    nv = model.n + (gv is not None)
    y = np.zeros(nv)
    yidx = np.asarray(yidx, int)
    if len(yidx) and yidx.max() >= nv:
        return -1.0
    y[yidx] = yval
    if (y < 0).any():
        return -1.0
    lb, m, _ = model.bound(y, gv)
    return lb

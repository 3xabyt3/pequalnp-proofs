# tool: C-FREE letter search for layout-101 'two products per colour' pieces (thread3d side form, fit A pA / fit B pB):
#       anneal the integer fit parameters (N,u,v,a_c,b_c,h_c per side, x, y) minimising the number of CLEAN words whose tensor
#       a(w) (x) b(w) lies in the span of that colour's WRONG-word tensors (mod p; 0 = every colour alive at length <= L for SOME C_c),
#       plus penalties for the side-form hyps (det A(e,true) != 0, det B(U) = 0 & rank 2 [--bud], A blank visible after every D c,
#       side A/B clauses 1-3 [--cl4: + clause 4]; clause 4 (without --cl4) and the K-clause are only checked at the end by check_layout101_sideform_hyps.py).
#       --graded: a clean word in the span of wrong words of length <= 1 / 2 / 3 costs 4 / 2 / 1 (steers deaths to longer words).
#       --cmask M: only colours in bitmask M count (pair/colour cores, e.g. 6 = colours 1 and 2).
#       C rank <= 2 is NOT imposed (relaxation): a hit needs the exact follow-up (null space of the wrong span with a rank <= 2 member).
# in:  --start DUMP|point.json (a --out file) (lr3g-family verbose check dump with 'side A: N=.. u=.. v=..' / 'colour c (..): a0=.. b0=.. h0=..' / 'x=.. y=..')
#      --pA 110 --pB 001 --L 3 --secs 280 --seed S [--bud] [--out best.json]
# out: progress lines 'best <cost> dead <d0,d1,d2> pen <p>' and the best point as JSON (same parameter names) in --out
# by:  w5 2026-12-27 (1c214e6f8e33)
import sys, re, json, time, random, itertools, argparse
import numpy as np

P = 32749
GRADED = False
CMASK = 7
CL4 = False
LET = [(None, False), (None, True)] + [(c, b) for c in range(3) for b in (False, True)]

def parse_start(fn):
    st = {}; side = None; x = y = None
    for l in open(fn):
        m = re.match(r'side ([AB]): N=(\[\[.*?\]\]) u=(\[.*?\]) v=(\[.*?\])', l)
        if m:
            side = m.group(1)
            st[side] = {'N': json.loads(m.group(2)), 'u': json.loads(m.group(3)), 'v': json.loads(m.group(4)), 'a': [], 'b': [], 'h': []}
        m = re.match(r'\s+colour (\d) \(.*?\): a0=(\[.*?\]) b0=(\[.*?\]) h0=(-?\d+)', l)
        if m and side:
            st[side]['a'].append(json.loads(m.group(2))); st[side]['b'].append(json.loads(m.group(3))); st[side]['h'].append(int(m.group(4)))
        if l.startswith('x='):
            x, y = [json.loads(s) for s in re.findall(r'(\[[-\d,]+\])', l)]
    st['x'], st['y'] = x, y
    return st

def flat(st):
    v = []
    for s in 'AB':
        d = st[s]; v += sum(d['N'], []) + d['u'] + d['v'] + sum(d['a'], []) + sum(d['b'], []) + d['h']
    return np.array(v + st['x'] + st['y'], dtype=np.int64)

def letters(vec, off, p):
    N = vec[off:off + 9].reshape(3, 3); u = vec[off + 9:off + 12]; v = vec[off + 12:off + 15]
    a = vec[off + 15:off + 24].reshape(3, 3); b = vec[off + 24:off + 33].reshape(3, 3); h = vec[off + 33:off + 36]
    M = {(None, False): N, (None, True): N + np.outer(u, v)}
    for c in range(3):
        K = N + np.outer(a[c], b[c]); M[(c, False)] = K
        uu = u + (h[c] * a[c] if p[c] == 0 else 0); vv = v + (h[c] * b[c] if p[c] == 1 else 0)
        M[(c, True)] = K + np.outer(uu, vv)
    return M

def det3(M): return int(round(np.linalg.det(M.astype(float))))
def rk(vs):
    A = np.array(vs, dtype=float)
    return 0 if A.size == 0 else np.linalg.matrix_rank(A)

class Model:
    def __init__(self, pA, pB, L, bud):
        self.pA, self.pB, self.bud = pA, pB, bud
        self.W = [list(w) for n in range(L + 1) for w in itertools.product(range(8), repeat=n) if sum(e < 2 for e in w) <= 1]
        self.wl = np.array([len(w) for w in self.W])
        self.okm = np.array([[all(LET[e][1] or LET[e][0] == c for e in w) for c in range(3)] for w in self.W])
        nb = [(c, b) for c in range(3) for b in (False, True)]
        self.W3 = [[]] + [[e] for e in nb] + [[e, f] for e in nb for f in nb if e[1] != f[1]]

    def runs(self, MA, MB, x, y):
        a = {(): x}; b = {(): y}; As = []; Bs = []
        for w in self.W:
            t = tuple(w)
            if t not in a: a[t] = MA[LET[w[-1]]] @ a[t[:-1]]
            if t not in b: b[t] = MB[LET[w[0]]] @ b[t[1:]]
            As.append(a[t]); Bs.append(b[t])
        return np.array(As), np.array(Bs)

    def dead(self, As, Bs):
        if GRADED:
            return [sum(w * d for w, d in zip((4, 2, 1), dl)) for dl in zip(*[self.dead1(As, Bs, l) for l in (1, 2, 3)])]
        return self.dead1(As, Bs, 3)

    def dead1(self, As, Bs, maxl):
        T = (As[:, :, None] * Bs[:, None, :]).reshape(len(As), 9) % P
        out = []
        for c in range(3):
            sel = ~self.okm[:, c] & (self.wl <= maxl)
            wr = T[sel].copy(); cl = T[self.okm[:, c]].copy()
            for col in range(9):
                nz = np.nonzero(wr[:, col])[0]
                if len(nz) == 0: continue
                r = wr[nz[0]].copy(); inv = pow(int(r[col]), P - 2, P); r = (r * inv) % P
                wr = (wr - np.outer(wr[:, col], r)) % P; cl = (cl - np.outer(cl[:, col], r)) % P
                wr[nz[0]] = 0
            out.append(int((~cl.any(axis=1)).sum()))
        return out

    def pen(self, MA, MB, x, y):
        pn = 0
        for e in [(None, True)] + [(c, True) for c in range(3)]:
            pn += det3(MA[e]) == 0
        BU = MB[(None, True)]
        if self.bud: pn += (det3(BU) != 0) + (rk(BU) < 2)
        for c in range(3):
            v = MA[(c, True)] @ x
            pn += np.array_equal(MA[(None, True)] @ v, MA[(None, False)] @ v)
        for (M, z) in ((MA, x), (MB, y)):
            zx, ux = M[(None, False)] @ z, M[(None, True)] @ z
            pn += not (ux.any() and rk([zx, ux]) > rk([zx]))
            pn += rk(M[(None, False)]) < 2
            for d in [None, 0, 1, 2]:
                vs = []
                for w in self.W3:
                    t = z
                    for e in w: t = M[e] @ t
                    vs.append(M[(d, True)] @ t)
                pn += rk(vs) < 2
            if CL4:
                tru = [(None, True)] + [(c, True) for c in range(3)]
                for (p, q, r) in [([], [], [])] + [cf for e in tru for cf in (([e], [], []), ([], [e], []), ([], [], [e]))]:
                    vs = []
                    for i in (0, 1):
                        for j in (0, 1):
                            for b in (False, True):
                                t = z
                                for e in p + [(j, b)] + q + [(i, False)] + r: t = M[e] @ t
                                vs.append(t)
                    nz = [t for t in vs if t.any()]
                    pn += (len(nz) == 0) or (len(nz) == len(vs) and rk(nz) == 1)
        return pn

    def cost(self, vec):
        MA = letters(vec, 0, self.pA); MB = letters(vec, 36, self.pB); x = vec[72:75]; y = vec[75:78]
        if np.abs(vec).max() > 40: return 10 ** 9, None, None
        As, Bs = self.runs(MA, MB, x, y)
        if max(np.abs(As).max(), np.abs(Bs).max()) > 2 ** 28: return 10 ** 9, None, None
        d = self.dead(As, Bs); pn = self.pen(MA, MB, x, y)
        return int(sum(d[c] for c in range(3) if CMASK >> c & 1) + 40 * pn), d, int(pn)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', required=True); ap.add_argument('--pA', default='110'); ap.add_argument('--pB', default='001')
    ap.add_argument('--L', type=int, default=3); ap.add_argument('--secs', type=float, default=280); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--bud', action='store_true'); ap.add_argument('--out', default=None); ap.add_argument('--T0', type=float, default=6.0); ap.add_argument('--graded', action='store_true'); ap.add_argument('--cmask', type=int, default=7); ap.add_argument('--cl4', action='store_true')
    a = ap.parse_args()
    global GRADED, CMASK, CL4; GRADED = a.graded; CMASK = a.cmask; CL4 = a.cl4
    random.seed(a.seed); np.random.seed(a.seed)
    m = Model([int(ch) for ch in a.pA], [int(ch) for ch in a.pB], a.L, a.bud)
    cur = np.array(json.load(open(a.start))['vec'], dtype=np.int64) if a.start.endswith('.json') else flat(parse_start(a.start))
    c, d, pn = m.cost(cur)
    best, bestv = c, cur.copy()
    print(f'start cost {c} dead {d} pen {pn}', flush=True)
    t0 = time.time(); it = 0; T = a.T0
    while time.time() - t0 < a.secs:
        it += 1
        nv = cur.copy(); k = random.randrange(len(nv))
        nv[k] += random.choice([-2, -1, 1, 2]) if random.random() < 0.8 else random.randint(-3, 3) - nv[k]
        c2, d2, p2 = m.cost(nv)
        if c2 <= c or random.random() < np.exp((c - c2) / T):
            cur, c = nv, c2
            if c < best:
                best, bestv = c, cur.copy()
                print(f'best {best} dead {d2} pen {p2} it {it} t {time.time() - t0:.0f}', flush=True)
                if a.out: json.dump({'vec': [int(t) for t in bestv], 'cost': int(best)}, open(a.out, 'w'))
                if best == 0: break
        T = max(0.3, T * 0.9995)
    print(f'END best {best} iters {it} ({(time.time() - t0) / max(it, 1) * 1000:.1f} ms/eval)')

if __name__ == '__main__':
    main()

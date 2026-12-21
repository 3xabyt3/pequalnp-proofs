"""screenwit.enc: spec -> CNF over small integer entries (mod 2^W score arithmetic), decode."""
from cnf import CNF, Arith, BV, ModRing
import model

class Encoder:
    def __init__(self, spec, bits=2, hbits=None, W=12, gauge=True, sbits=None, primes=(), fixed=None, lo=None, hi=None, Wacc=12):
        self.fixed = fixed or {}; self.vlo = lo; self.vhi = hi
        self.Wacc = max(W, Wacc) if W > 0 else 0
        self.spec = spec; self.bits = bits; self.hbits = hbits or bits; self.sbits = sbits or bits; self.W = W
        self.f = CNF(); self.ar = Arith(self.f, W); self.EX = 64  # cap for exact small quantities
        self.params = {}  # name -> BV (for decode)
        self.gauge = gauge
        self.alpha = {}; self.beta = {}; self.zc = {}; self.words_done = set()
        self.build_base()
        self.primes = list(primes); self.chan = {}
        for p in self.primes: self.build_prime(p)

    class _Bin:
        def __init__(self, ar, cap): self.ar = ar; self.cap = cap
        def add(self, x, y): return self.ar.add(x, y, cap=self.cap)
        def mul(self, x, y): return self.ar.mul(x, y, self.cap)
        def zero_lit(self, x): return self.ar.is_zero_lit(x)

    def build_prime(self, p):
        R = ModRing(self.f, p)
        def el(bv):
            cv = bv.const_val()
            return R.const(cv) if cv is not None else R.from_bv(bv)
        ch = {'R': R, 'M': {}, 'al': {}, 'be': {}, 'z': {}}
        for s in 'AB':
            r = self.spec['sides'][s]['r']; pp = self.spec['sides'][s]['p']
            N, u, v, a, b, h = self.side_params[s]
            N = [[el(t) for t in row] for row in N]; u = [el(t) for t in u]; v = [el(t) for t in v]
            Ms = [N, [[R.add(N[i][j], R.mul(u[i], v[j])) for j in range(3)] for i in range(3)]]
            for c in range(3):
                F = [row[:] for row in N]
                for k in range(r[c]):
                    ak = [el(t) for t in a[c][k]]; bk = [el(t) for t in b[c][k]]
                    F = [[R.add(F[i][j], R.mul(ak[i], bk[j])) for j in range(3)] for i in range(3)]
                uu = u[:]; vv = v[:]
                for k in range(2):
                    if pp[c] <= k < r[c]: uu = [R.add(uu[i], R.mul(el(h[c][k]), el(a[c][k][i]))) for i in range(3)]
                    if k < pp[c]: vv = [R.add(vv[i], R.mul(el(h[c][k]), el(b[c][k][i]))) for i in range(3)]
                Ms += [F, [[R.add(F[i][j], R.mul(uu[i], vv[j])) for j in range(3)] for i in range(3)]]
            ch['M'][s] = Ms
        ch['x'] = [el(t) for t in self.x]; ch['y'] = [el(t) for t in self.y]
        if not self.cform:
            ch['P'] = [[[el(t) for t in self.Pp[c][k]] for k in range(2)] for c in range(3)]
            ch['Q'] = [[[el(t) for t in self.Qp[c][k]] for k in range(2)] for c in range(3)]
        else:
            ch['C'] = [[[el(t) for t in self.Cp[c][i]] for i in range(3)] for c in range(3)]
        self.chan[p] = ch

    def _pdot(self, R, xs, ys):
        acc = 0
        for x, y in zip(xs, ys): acc = R.add(acc, R.mul(x, y))
        return acc

    def pal(self, ch, w):
        if w == (): return ch['x']
        if w not in ch['al']:
            Mx = ch['M']['A'][w[-1]]; z = self.pal(ch, w[:-1])
            ch['al'][w] = [self._pdot(ch['R'], Mx[i], z) for i in range(3)]
        return ch['al'][w]

    def pbe(self, ch, w):
        if w == (): return ch['y']
        if w not in ch['be']:
            if self.spec['rev']: Mx = ch['M']['B'][w[0]]; z = self.pbe(ch, w[1:])
            else: Mx = ch['M']['B'][w[-1]]; z = self.pbe(ch, w[:-1])
            ch['be'][w] = [self._pdot(ch['R'], Mx[i], z) for i in range(3)]
        return ch['be'][w]

    def pz(self, p, w, c):
        ch = self.chan[p]; R = ch['R']
        if (w, c) in ch['z']: return ch['z'][(w, c)]
        a = self.pal(ch, w); b = self.pbe(ch, w)
        if not self.cform:
            t = 0
            for k in range(2):
                t = R.add(t, R.mul(self._pdot(R, ch['P'][c][k], a), self._pdot(R, ch['Q'][c][k], b)))
        else:
            t = 0
            for i in range(3):
                t = R.add(t, R.mul(a[i], self._pdot(R, ch['C'][c][i], b)))
        ch['z'][(w, c)] = t; return t

    def units_for(self, W, names):
        """unit clauses fixing the named params to the values in witness W (planted tests)"""
        def get(name):
            if name[0] in 'xy' and len(name) == 2: return W[name[0]][int(name[1])]
            if name[0] in 'PQ': return W[name[0]][int(name[1])][int(name[2])][int(name[3])]
            if name[0] == 'C': return W['C'][int(name[1])][int(name[2])][int(name[3])]
            s, rest = name.split('.')
            S = W[s]
            if rest[0] == 'N': return S['N'][int(rest[1])][int(rest[2])]
            if rest[0] in 'uv': return S[rest[0]][int(rest[1])]
            if rest[0] in 'ab': return S[rest[0]][int(rest[1])][int(rest[2])][int(rest[3])]
            if rest[0] == 'h': return S['h'][int(rest[1])][int(rest[2])]
        out = []
        for n in names:
            bv = self.params[n]; v = get(n); nb = len(bv.bits)
            assert bv.lo <= v <= bv.hi, (n, v)
            for i, b in enumerate(bv.bits):
                bit = (v >> i) & 1 if i < nb - 1 else (v < 0)
                out.append(b if bit else -b)
        return out

    def P(self, name, nb=None):
        if name in self.fixed:
            bv = self.ar.const(self.fixed[name]); self.params[name] = bv; return bv
        bv = self.ar.param(nb or self.bits); self.params[name] = bv
        # optional narrower value range (e.g. -1..1): forbid values outside [lo, hi]
        if self.vlo is not None or self.vhi is not None:
            n = len(bv.bits)
            for v in range(bv.lo, bv.hi + 1):
                if (self.vlo is not None and v < self.vlo) or (self.vhi is not None and v > self.vhi):
                    self.f.add([(-b if ((v >> i) & 1 if i < n - 1 else v < 0) else b) for i, b in enumerate(bv.bits)])
        return bv

    def gauge_vec(self, which):
        """x / y fixed by GL(3) gauge: entries 'z'->0, 'nz'->1, else e_j at the first free index."""
        cons = {ex[2]: ex[3] for ex in self.spec['extras'] if ex[0] == 'vec' and ex[1] == which}
        v = [1 if cons.get(i) == 'nz' else 0 for i in range(3)]
        if not any(v):
            j = next(i for i in range(3) if cons.get(i) != 'z'); v[j] = 1
        return v

    def build_base(self):
        sp = self.spec; ar = self.ar; ex = self.EX
        self.M = {}
        self.side_params = {}
        for s in 'AB':
            r = sp['sides'][s]['r']; p = sp['sides'][s]['p']
            N0 = any(e[0] == 'N' and e[1] == s and e[2] == 'z' for e in sp['extras'])
            N = [[ar.const(0) if N0 else self.P(f'{s}.N{i}{j}') for j in range(3)] for i in range(3)]
            u = [self.P(f'{s}.u{i}') for i in range(3)]; v = [self.P(f'{s}.v{i}') for i in range(3)]
            a = [[None, None] for _ in range(3)]; b = [[None, None] for _ in range(3)]; h = [[None, None] for _ in range(3)]
            for c in range(3):
                for k in range(2):
                    if k < r[c]: a[c][k] = [self.P(f'{s}.a{c}{k}{i}') for i in range(3)]
                    if k < max(r[c], p[c]): b[c][k] = [self.P(f'{s}.b{c}{k}{i}') for i in range(3)]
                    if (p[c] <= k < r[c]) or k < p[c]: h[c][k] = self.P(f'{s}.h{c}{k}', self.hbits)
            self.side_params[s] = (N, u, v, a, b, h)
            mul = lambda x, y: ar.mul(x, y, ex)
            add = lambda x, y: ar.add(x, y, cap=ex)
            Ms = [N, [[add(N[i][j], mul(u[i], v[j])) for j in range(3)] for i in range(3)]]
            for c in range(3):
                F = [row[:] for row in N]
                for k in range(r[c]):
                    F = [[add(F[i][j], mul(a[c][k][i], b[c][k][j])) for j in range(3)] for i in range(3)]
                uu = u[:]; vv = v[:]
                for k in range(2):
                    if p[c] <= k < r[c]: uu = [add(uu[i], mul(h[c][k], a[c][k][i])) for i in range(3)]
                    if k < p[c]: vv = [add(vv[i], mul(h[c][k], b[c][k][i])) for i in range(3)]
                D = [[add(F[i][j], mul(uu[i], vv[j])) for j in range(3)] for i in range(3)]
                Ms += [F, D]
            self.M[s] = Ms
        # extras
        for e in sp['extras']:
            if e[0] == 'N' and e[2] == 'nz':
                N = self.side_params[e[1]][0]; self.f.add([b for row in N for x in row for b in x.bits])
            elif e[0] == 'T':
                N, u, v = self.side_params[e[1]][:3]
                if e[2] == 'nz':
                    self.f.add([b for x in u for b in x.bits]); self.f.add([b for x in v for b in x.bits])
                else:
                    # u = 0 or v = 0
                    lu = True
                    for x in u: lu = self.f.AND(lu, self.ar.is_zero_lit(x))
                    lv = True
                    for x in v: lv = self.f.AND(lv, self.ar.is_zero_lit(x))
                    self.f.add([lu, lv])
            elif e[0] == 'det':
                d = self.det(self.M[e[1]][1 if e[2] else 0])
                (self.ar.assert_zero if e[3] == 'z' else self.ar.assert_nonzero)(d)
        for s, pat in sp['detpat'].items():
            for c in range(3):
                if pat[c] == 'x': continue
                d = self.det(self.M[s][3 + 2 * c])
                (self.ar.assert_zero if pat[c] == 'T' else self.ar.assert_nonzero)(d)
        for s, cs in sp['minor'].items():
            for c in cs:
                D = self.M[s][3 + 2 * c]; lits = []
                for i in range(3):
                    for k in range(i + 1, 3):
                        for j in range(3):
                            for l in range(j + 1, 3):
                                m = self.ar.add(self.ar.mul(D[i][j], D[k][l], self.EX), self.ar.mul(D[i][l], D[k][j], self.EX), sub=True, cap=self.EX)
                                lits.append(self.f.NOT(self.ar.is_zero_lit(m)))
                self.f.add(lits)
        # gauge-fixed start vectors
        if self.gauge:
            self.x = [self.ar.const(t) for t in self.gauge_vec('x')]
            self.y = [self.ar.const(t) for t in self.gauge_vec('y')]
        else:
            self.x = [self.P(f'x{i}') for i in range(3)]; self.y = [self.P(f'y{i}') for i in range(3)]
            for e in sp['extras']:
                if e[0] == 'vec':
                    bv = (self.x if e[1] == 'x' else self.y)[e[2]]
                    (self.ar.assert_zero if e[3] == 'z' else self.ar.assert_nonzero)(bv)
        # scores
        self.cform = sp['score'] != 'p2' or getattr(self, 'use_cform', True)
        if not self.cform:
            self.Pp = [[[self.P(f'P{c}{k}{i}', self.sbits) for i in range(3)] for k in range(2)] for c in range(3)]
            self.Qp = [[[self.P(f'Q{c}{k}{i}', self.sbits) for i in range(3)] for k in range(2)] for c in range(3)]
        else:
            # full score matrix C_c; for two-product statements C_c = sum_k P_k Q_k^T  <=>  rank C_c <= 2  <=>  det C_c = 0
            # (an integer matrix of rank <= 2 is a sum of two integer rank-1 terms up to a positive scale: Smith form)
            self.Cp = [[[self.P(f'C{c}{i}{j}', self.sbits) for j in range(3)] for i in range(3)] for c in range(3)]
            if sp['score'] == 'p2':
                for c in range(3): self.ar.assert_zero(self.det(self.Cp[c]))

    def det(self, D):
        ar = self.ar; ex = self.EX
        m = lambda x, y: ar.mul(x, y, ex)
        t = None
        for (i, j, k, sg) in ((0, 1, 2, 1), (0, 2, 1, -1), (1, 0, 2, -1), (1, 2, 0, 1), (2, 0, 1, 1), (2, 1, 0, -1)):
            term = m(m(D[0][i], D[1][j]), D[2][k])
            t = term if t is None else ar.add(t, term, sub=(sg < 0), cap=ex)
            if t is term and sg < 0: t = ar.neg(t)
        return t

    def mv(self, Mx, z):
        return [self.ar.dot(Mx[i], z) for i in range(3)]

    def al(self, w):
        if w == (): return self.x
        if w not in self.alpha: self.alpha[w] = self.mv(self.M['A'][w[-1]], self.al(w[:-1]))
        return self.alpha[w]

    def be(self, w):
        if w == (): return self.y
        if w not in self.beta:
            if self.spec['rev']: self.beta[w] = self.mv(self.M['B'][w[0]], self.be(w[1:]))
            else: self.beta[w] = self.mv(self.M['B'][w[-1]], self.be(w[:-1]))
        return self.beta[w]

    def z(self, w, c, cap=None):
        if cap is not None and cap != self.W:
            old = (self.ar.cap, self.alpha, self.beta, self.zc, self.W)
            self.__dict__.setdefault('_caches', {}).setdefault(cap, ({}, {}, {}))
            self.alpha, self.beta, self.zc = self._caches[cap]; self.ar.cap = cap; self.W = cap
            try: return self.z(w, c)
            finally: self.ar.cap, self.alpha, self.beta, self.zc, self.W = old
        if (w, c) in self.zc: return self.zc[(w, c)]
        a = self.al(w); b = self.be(w); ar = self.ar
        if not self.cform:
            t = None
            for k in range(2):
                pa = ar.dot(self.Pp[c][k], a); qb = ar.dot(self.Qp[c][k], b)
                pr = ar.mul(pa, qb); t = pr if t is None else ar.add(t, pr)
        elif all(t.const_val() is not None for t in b):
            # beta constant (e.g. LNS with side B fixed): gamma = C_c beta is linear in C, then alpha . gamma
            g = [ar.dot(self.Cp[c][i], b) for i in range(3)]
            t = ar.dot(a, g)
        elif all(t.const_val() is not None for t in a):
            d = [ar.dot([self.Cp[c][i][j] for i in range(3)], a) for j in range(3)]
            t = ar.dot(d, b)
        else:
            key = ('ab', w)
            if key not in self.zc:
                self.zc[key] = [[ar.mul(a[i], b[j]) for j in range(3)] for i in range(3)]
            ab = self.zc[key]
            t = ar.dot([self.Cp[c][i][j] for i in range(3) for j in range(3)], [ab[i][j] for i in range(3) for j in range(3)])
        self.zc[(w, c)] = t; return t

    def add_word(self, w, c, kind, cap=None):
        """kind: 'rej' (z=0) or 'acc' (z!=0); cap: modulus width 2^cap for this condition (default W)"""
        if (w, c, kind, cap) in self.words_done: return
        self.words_done.add((w, c, kind, cap))
        zlits = []
        if kind == 'acc' and cap is None and self.W > 0 and self.Wacc > self.W:
            cap_eff = self.Wacc   # clean scores: wider modulus (clean words use few letters, so the extra trie is small)
        else:
            cap_eff = cap
        if self.W > 0 or cap is not None:
            zz = self.z(w, c, cap_eff); zlits.append(self.ar.is_zero_lit(zz))
        if cap is None:
            for p in self.primes: zlits.append(self.chan[p]['R'].zero_lit(self.pz(p, w, c)))
        if kind == 'acc' and zlits and all(l is True for l in zlits):
            self.__dict__.setdefault('structural', []).append((w, c, 'clean word has score identically 0 for all parameters'))
        r = []
        if getattr(self, 'relax', None) is not None:
            rv = self.f.new(); self.relax.append((rv, (w, c, kind))); r = [rv]
        if kind == 'rej':
            for l in zlits: self.f.add([l] + r)
        else:
            self.f.add([self.f.NOT(l) for l in zlits] + r)

    def atmost(self, lits, K):
        """sequential-counter encoding of sum(lits) <= K"""
        f = self.f; n = len(lits)
        if K >= n: return
        if K == 0:
            for x in lits: f.add([-x])
            return
        s = [[f.new() for _ in range(K)] for _ in range(n - 1)]
        f.add([-lits[0], s[0][0]])
        for j in range(1, K): f.add([-s[0][j]])
        for i in range(1, n - 1):
            x = lits[i]
            f.add([-x, s[i][0]]); f.add([-s[i - 1][0], s[i][0]])
            for j in range(1, K):
                f.add([-x, -s[i - 1][j - 1], s[i][j]]); f.add([-s[i - 1][j], s[i][j]])
            f.add([-x, -s[i - 1][K - 1]])
        f.add([-lits[n - 1], -s[n - 2][K - 1]])

    def add_word_prime(self, w, c, p):
        """extra rejection channel: z == 0 mod p (for words spurious modulo 2^W)"""
        if p not in self.chan: self.build_prime(p)
        if (w, c, 'rej', p) in self.words_done: return False
        self.words_done.add((w, c, 'rej', p))
        self.f.add([self.chan[p]['R'].zero_lit(self.pz(p, w, c))])
        return True

    def conds(self, core=3):
        rej, acc = model.core_limits(self.spec, core)
        ws = model.words(max(rej, acc), self.spec['words']['l3nb'])
        out = []
        for w in ws:
            for c in range(3):
                cl = model.clean(w, c)
                if cl and len(w) <= acc: out.append((w, c, 'acc'))
                if not cl and len(w) <= rej: out.append((w, c, 'rej'))
        return out

    def decode(self, model_bits):
        def val(bv):
            bits = [b if isinstance(b, bool) else (model_bits.get(abs(b), False) == (b > 0)) for b in bv.bits]
            v = sum(1 << i for i, t in enumerate(bits) if t)
            if bits[-1]: v -= 1 << len(bits)
            return v
        W = {}
        for s in 'AB':
            N, u, v, a, b, h = self.side_params[s]
            Z = [0, 0, 0]
            W[s] = {'N': [[val(t) for t in row] for row in N], 'u': [val(t) for t in u], 'v': [val(t) for t in v],
                    'a': [[[val(t) for t in a[c][k]] if a[c][k] else Z[:] for k in range(2)] for c in range(3)],
                    'b': [[[val(t) for t in b[c][k]] if b[c][k] else Z[:] for k in range(2)] for c in range(3)],
                    'h': [[val(h[c][k]) if h[c][k] is not None else 0 for k in range(2)] for c in range(3)]}
        W['x'] = [val(t) for t in self.x]; W['y'] = [val(t) for t in self.y]
        if not self.cform:
            W['P'] = [[[val(t) for t in self.Pp[c][k]] for k in range(2)] for c in range(3)]
            W['Q'] = [[[val(t) for t in self.Qp[c][k]] for k in range(2)] for c in range(3)]
        else:
            W['C'] = [[[val(t) for t in self.Cp[c][i]] for i in range(3)] for c in range(3)]
            if self.spec['score'] == 'p2':
                W = model.c_to_pq(W)
        return W

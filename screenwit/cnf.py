"""screenwit.cnf: tiny bit-blaster (two's complement, exact bound tracking, optional modular cap) with constant folding."""

class CNF:
    def __init__(self):
        self.nv = 0; self.cls = []; self.cache = {}
    def new(self):
        self.nv += 1; return self.nv
    def add(self, c):
        out = []
        for l in c:
            if l is True: return
            if l is False: continue
            out.append(l)
        if not out: self.cls.append([])  # empty clause = UNSAT
        else: self.cls.append(out)
    # gates
    def NOT(self, a):
        return (not a) if isinstance(a, bool) else -a
    def AND(self, a, b):
        if a is False or b is False: return False
        if a is True: return b
        if b is True: return a
        if a == b: return a
        if a == -b: return False
        k = ('&', min(a, b), max(a, b))
        if k in self.cache: return self.cache[k]
        o = self.new(); self.cls += [[-o, a], [-o, b], [o, -a, -b]]; self.cache[k] = o; return o
    def OR(self, a, b):
        return self.NOT(self.AND(self.NOT(a), self.NOT(b)))
    def XOR(self, a, b):
        if isinstance(a, bool) and isinstance(b, bool): return a != b
        if a is False: return b
        if b is False: return a
        if a is True: return self.NOT(b)
        if b is True: return self.NOT(a)
        if a == b: return False
        if a == -b: return True
        k = ('^', min(abs(a), abs(b)), max(abs(a), abs(b)))
        s = (a < 0) != (b < 0)
        if k not in self.cache:
            x, y = abs(a), abs(b); o = self.new()
            self.cls += [[-o, x, y], [-o, -x, -y], [o, -x, y], [o, x, -y]]; self.cache[k] = o
        o = self.cache[k]; return -o if s else o
    def MAJ(self, a, b, c):
        consts = [t for t in (a, b, c) if isinstance(t, bool)]
        if consts:
            vs = [t for t in (a, b, c) if not isinstance(t, bool)]
            nt = sum(1 for t in consts if t)
            if len(consts) == 3: return nt >= 2
            if len(consts) == 2:
                return True if nt == 2 else (False if nt == 0 else vs[0])
            # one constant
            return self.OR(vs[0], vs[1]) if consts[0] else self.AND(vs[0], vs[1])
        k = ('M',) + tuple(sorted((a, b, c)))
        if k in self.cache: return self.cache[k]
        o = self.new()
        self.cls += [[-o, a, b], [-o, a, c], [-o, b, c], [o, -a, -b], [o, -a, -c], [o, -b, -c]]
        self.cache[k] = o; return o
    def FA(self, a, b, c):
        return self.XOR(self.XOR(a, b), c), self.MAJ(a, b, c)
    def write(self, path, extra=()):
        with open(path, 'w') as f:
            f.write('p cnf %d %d\n' % (self.nv, len(self.cls) + len(extra)))
            for c in self.cls: f.write(' '.join(map(str, c)) + ' 0\n')
            for c in extra: f.write(' '.join(map(str, c)) + ' 0\n')

def need_bits(lo, hi):
    n = 1
    while not (-(1 << (n - 1)) <= lo and hi <= (1 << (n - 1)) - 1): n += 1
    return n

class BV:
    """signed integer as bits (LSB first). lo/hi exact bounds, or None when value is only known mod 2^len(bits)."""
    __slots__ = ('bits', 'lo', 'hi')
    def __init__(self, bits, lo, hi):
        self.bits = bits; self.lo = lo; self.hi = hi
    @property
    def exact(self): return self.lo is not None
    def const_val(self):
        if all(isinstance(b, bool) for b in self.bits):
            v = sum((1 << i) for i, b in enumerate(self.bits) if b)
            if self.bits[-1]: v -= 1 << len(self.bits)
            return v
        return None

class Arith:
    def __init__(self, cnf, cap):
        self.f = cnf; self.cap = cap
    def const(self, v):
        n = need_bits(v, v)
        return BV([bool((v >> i) & 1) for i in range(n)], v, v)
    def param(self, nbits):
        bits = [self.f.new() for _ in range(nbits)]
        return BV(bits, -(1 << (nbits - 1)), (1 << (nbits - 1)) - 1)
    def ext(self, x, n):
        b = x.bits[:n]
        while len(b) < n: b.append(x.bits[-1])
        return b
    def _width(self, lo, hi, cap):
        if lo is None: return cap, None, None
        n = need_bits(lo, hi)
        if n > cap: return cap, None, None
        return n, lo, hi
    def add(self, x, y, sub=False, cap=None):
        cap = cap or self.cap
        if x.exact and y.exact:
            lo, hi = (x.lo - y.hi, x.hi - y.lo) if sub else (x.lo + y.lo, x.hi + y.hi)
            n, lo, hi = self._width(lo, hi, cap)
        else:
            n, lo, hi = min(cap, max(len(x.bits), len(y.bits)) + 1), None, None
            n = cap
        if x.const_val() == 0 and not sub: return self.resize(y, n, lo, hi)
        if y.const_val() == 0: return self.resize(x, n, lo, hi)
        a = self.ext(x, n); b = self.ext(y, n)
        if sub: b = [self.f.NOT(t) for t in b]
        c = bool(sub); out = []
        for i in range(n):
            s, c = self.f.FA(a[i], b[i], c)
            out.append(s)
        return BV(out, lo, hi)
    def resize(self, x, n, lo, hi):
        return BV(self.ext(x, n), lo, hi)
    def neg(self, x):
        return self.add(self.const(0), x, sub=True)
    def mul(self, x, y, cap=None):
        cap = cap or self.cap
        if x.exact and y.exact:
            cands = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi]
            n, lo, hi = self._width(min(cands), max(cands), cap)
        else:
            n, lo, hi = cap, None, None
        cx, cy = x.const_val(), y.const_val()
        if cx == 0 or cy == 0: return self.const(0)
        if cx is not None and cy is not None: return self.resize(self.const(cx * cy), n, lo, hi) if need_bits(cx*cy, cx*cy) <= n else self._trunc_const(cx * cy, n)
        if cy is not None: x, y, cx, cy = y, x, cy, cx
        if cx is not None:
            # constant times y: shift-add of |c|, negate if c < 0
            c = abs(cx); acc = None; i = 0
            ye = self.ext(y, n)
            while c:
                if c & 1:
                    row = BV(([False] * i + ye)[:n], None, None)
                    acc = row if acc is None else self.add(acc, row, cap=n)
                c >>= 1; i += 1
            acc = BV(self.ext(acc, n), None, None)
            if cx < 0: acc = self.add(self.const(0), acc, sub=True, cap=n)
            return BV(acc.bits[:n], lo, hi)
        # general: rows of the narrower operand (sign-extended to n)
        if len(x.bits) > len(y.bits): x, y = y, x
        xe = self.ext(x, n); ye = self.ext(y, n)
        # use: x has len(x.bits) significant bits; bits above are sign copies -> value x = sum_{i<w-1} x_i 2^i - x_{w-1} 2^{w-1}
        w = min(len(x.bits), n)
        acc = None
        for i in range(w):
            row = [False] * i + [self.f.AND(xe[i], ye[j]) for j in range(n - i)]
            rb = BV(row, None, None)
            if i == w - 1 and w < n or (i == n - 1 and len(x.bits) >= n and False):
                pass
            if i == w - 1 and len(x.bits) <= n:
                acc = rb if acc is None else self.add(acc, rb, sub=True, cap=n)  # sign bit has weight -2^(w-1)
            else:
                acc = rb if acc is None else self.add(acc, rb, cap=n)
        if w == 1 and len(x.bits) <= n:
            acc = self.add(self.const(0), acc, sub=True, cap=n)
        return BV(self.ext(acc, n)[:n], lo, hi)
    def _trunc_const(self, v, n):
        return BV([bool((v >> i) & 1) for i in range(n)], None, None)
    def dot(self, xs, ys, cap=None):
        acc = None
        for x, y in zip(xs, ys):
            t = self.mul(x, y, cap)
            acc = t if acc is None else self.add(acc, t, cap=cap)
        return acc
    def is_zero_lit(self, x):
        """literal true iff x == 0 (mod 2^len if inexact)"""
        o = True
        for b in x.bits: o = self.f.AND(o, self.f.NOT(b))
        return o
    def assert_zero(self, x):
        for b in x.bits: self.f.add([self.f.NOT(b)])
    def assert_nonzero(self, x):
        self.f.add(list(x.bits))

class ModRing:
    """arithmetic mod an odd prime p with one-hot encoded residues; elements are int constants or lists of p literals."""
    def __init__(self, cnf, p):
        self.f = cnf; self.p = p; self.cache = {}
    def const(self, v): return v % self.p
    def _fresh(self):
        z = [self.f.new() for _ in range(self.p)]
        self.f.add(z)
        for i in range(self.p):
            for j in range(i + 1, self.p): self.f.add([-z[i], -z[j]])
        return z
    def from_bv(self, bv):
        """residue of a (small, exact) BV param"""
        key = ('bv', tuple(bv.bits))
        if key in self.cache: return self.cache[key]
        n = len(bv.bits); vals = {}
        for v in range(bv.lo, bv.hi + 1):
            lit = True
            for i, b in enumerate(bv.bits):
                bit = (v >> i) & 1 if i < n - 1 else (v < 0)
                lit = self.f.AND(lit, b if bit else self.f.NOT(b))
            vals.setdefault(v % self.p, []).append(lit)
        z = []
        for r in range(self.p):
            ls = vals.get(r, [])
            if not ls: z.append(False); continue
            o = self.f.new()
            for l in ls: self.f.add([self.f.NOT(l), o])
            self.f.add([-o] + ls)
            z.append(o)
        self.cache[key] = z
        return z
    def _binop(self, x, y, op):
        p = self.p
        if isinstance(x, int) and isinstance(y, int): return op(x, y) % p
        if isinstance(x, int): x, y = y, x
        if isinstance(y, int):
            if op(1, 1) == 2:  # add: rotate
                return [x[(k - y) % p] for k in range(p)]
            if y % p == 0: return 0
            inv = pow(y, -1, p)
            return [x[(k * inv) % p] for k in range(p)]
        key = (op(1, 1), tuple(x), tuple(y))
        if key in self.cache: return self.cache[key]
        z = self._fresh()
        for i in range(p):
            if x[i] is False: continue
            for j in range(p):
                if y[j] is False: continue
                self.f.add([self.f.NOT(x[i]), self.f.NOT(y[j]), z[op(i, j) % p]])
        self.cache[key] = z
        return z
    def add(self, x, y): return self._binop(x, y, lambda a, b: a + b)
    def sub(self, x, y): return self.add(x, self.mul(y, -1 % self.p))
    def mul(self, x, y): return self._binop(x, y, lambda a, b: a * b)
    def zero_lit(self, x):
        if isinstance(x, int): return x % self.p == 0
        return x[0]

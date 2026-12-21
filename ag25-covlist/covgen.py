"""covlist generator core: exact mirror of AG25L.dfs, tree split, Lean text for one class / g-bound."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from core import *

def lit(n):
    """short numerals: big Nats as AG25C.nat32 [little-endian 32-bit chunks]"""
    if n < 10 ** 9:
        return str(n)
    ch = []
    while n:
        ch.append(n & 0xFFFFFFFF); n >>= 32
    return '(AG25C.nat32 [' + ','.join(map(str, ch)) + '])'

def EXm(b, cols):
    """expanded mask: field j all-ones iff bit j of cols"""
    f = (1 << b) - 1
    return sum(f << (b * j) for j in range(NC) if cols >> j & 1)

def pkv(b, vals):
    return sum(v << (b * j) for j, v in enumerate(vals))

class Inst:
    """one DFS instance: class j (j None = all closed sets, constant cap)"""
    def __init__(s, T, bw, t, j, V, b=None, order='rj_first', ents=None):
        s.T, s.bw, s.t, s.j = T, bw, t, j
        tot = sum(sum(T[i]) for i in range(NR)) + 6 * sum(bw)
        s.b = b or (tot + 2).bit_length()
        assert tot < (1 << s.b) - 1
        s.K = (1 << s.b) - 1
        s.V = V                      # list (pattern table) or int (constant: Vt = V, vb large)
        s.rj = R[j] if j is not None else []
        s.Sp = sorted(set(S) - {j}) if j is not None else []
        s.spmask = sum(1 << k for k in s.Sp)
        s.F = [i for i in range(NR) if not al(i, j)] if j is not None else []
        s.ents = ents or s.make_ents(order)
        n = len(s.ents)
        s.rest = [[0] * NC for _ in range(n + 1)]
        for idx in range(n - 1, -1, -1):
            r = s.ents[idx][0]
            s.rest[idx] = [s.rest[idx + 1][k] + T[r][k] for k in range(NC)]
        s.lv = [0] * (n + 1); s.lv[n] = s.spmask
        for idx in range(n - 1, -1, -1):
            s.lv[idx] = s.lv[idx + 1] & okm[s.ents[idx][0]]
        s.notin = [F30 & ~sum(1 << k for k in range(NC) if r in R[k]) for r in range(NR)]
        s.full = (1 << len(s.rj)) - 1 if s.rj else 0

    def make_ents(s, order):
        free = [i for i in range(NR) if i not in s.F]
        rw = {i: sum(s.T[i]) for i in free}
        a = sorted([i for i in free if i in s.rj], key=lambda i: -rw[i])
        bb = sorted([i for i in free if i not in s.rj], key=lambda i: -rw[i])
        return [(i, 2) for i in s.F] + [(i, 1) for i in a + bb]

    def cap(s, Pm):
        return s.V if isinstance(s.V, int) else s.V[Pm]

    def bound(s, st, idx):
        E, Sw, Z6, Y, Pm, X = st
        Z3 = Y[0] | Y[1] | Y[2] | Y[3] | Y[4]
        tot = 0; k = 0; EE = E; rest = s.rest[idx]; bw = s.bw; t = s.t
        while EE:
            if EE & 1:
                tot += 2 * bw[k] + Sw[k] + rest[k]
                if Z3 >> k & 1: tot += (t - 2) * bw[k]
                if Z6 >> k & 1: tot += (6 - t) * bw[k]
            EE >>= 1; k += 1
        return tot

    def root(s):
        return (F30, [0] * NC, F30, (F30,) * 5, s.full, ())

    def inc(s, idx, st):
        E, Sw, Z6, Y, Pm, X = st; r = s.ents[idx][0]
        return (E & okm[r], [Sw[k] + s.T[r][k] for k in range(NC)], Z6, Y, Pm, X)

    def exc(s, idx, st):
        E, Sw, Z6, Y, Pm, X = st; r, fl = s.ents[idx]
        nz = s.notin[r]
        Y2 = tuple(y if al(r, jj) else y & nz for y, jj in zip(Y, S))
        Pm2 = Pm & ~(1 << s.rj.index(r)) if r in s.rj else Pm
        X2 = X if fl == 2 else ((F30 & ~okm[r]),) + X
        return (E, Sw, Z6 & nz, Y2, Pm2, X2)

    def pruned(s, idx, st):
        """node closed without children: bound, live column, or leaf test"""
        n = len(s.ents)
        if s.bound(st, idx) + 1 <= s.cap(st[4]): return True
        if idx == n:
            return st[0] & s.spmask != 0
        return st[0] & s.lv[idx] != 0

    def children(s, idx, st):
        """(include, exclude) : each None (closed by a local test) or child state"""
        r, fl = s.ents[idx]; E, X = st[0], st[5]
        if fl == 2: ci = None
        elif any((E & okm[r]) & x == 0 for x in X): ci = None
        else: ci = s.inc(idx, st)
        if fl != 2 and E & ~okm[r] & F30 == 0: ce = None
        else: ce = s.exc(idx, st)
        return ci, ce

    def count(s, idx, st, limit=None):
        """nodes of the dfs evaluation below (idx, st); raises if the dfs is false"""
        cnt = 1
        if s.pruned(idx, st): return 1
        if idx == len(s.ents):
            raise ValueError('dfs fails at a leaf')
        ci, ce = s.children(idx, st)
        if ci is not None: cnt += s.count(idx + 1, ci)
        if ce is not None: cnt += s.count(idx + 1, ce)
        return cnt

def fin_set(xs):
    return '∅' if not xs else '{' + ', '.join(map(str, sorted(xs))) + '}'

def shared_lean(ns, T, bw):
    """namespace with the row masks, prices, residual column masks (shared by all classes)"""
    L = [f'namespace {ns}', 'open AG25L']
    L.append(f'def m : List ℕ := [{",".join(map(str, M))}]')
    L.append('def TW : List (List ℕ) := [' + ',\n  '.join('[' + ','.join(map(str, T[i])) + ']' for i in range(NR)) + ']')
    L.append('def T (i : Fin 25) (k : ℕ) : ℕ := (TW.getD i.val []).getD k 0')
    L.append(f'def BW : List ℕ := [{",".join(map(str, bw))}]')
    L.append('def bw (k : ℕ) : ℕ := BW.getD k 0')
    L.append(f'def RkM : List ℕ := [{",".join(map(str, Rm))}]')
    L.append(f'end {ns}\n')
    return L

def emit_inst(I, ns, shared, limit=30000, stub=False):
    """Lean text for one Inst: Prm, entries, split Sound theorems, the class theorem `cls`."""
    b = I.b; L = []
    out = L.append
    out(f'namespace {ns}')
    out(f'open AG25L')
    out('set_option maxRecDepth 100000')
    assert not isinstance(I.V, int), 'pattern table must be a 4096-list (g-mode: constant list)'
    vb = max(I.V).bit_length() + 1
    Vt = sum(v << (vb * q) for q, v in enumerate(I.V))
    Bt = pkv(b, [(I.t - 2) * I.bw[k] for k in range(NC)])
    B6 = pkv(b, [(6 - I.t) * I.bw[k] for k in range(NC)])
    spx = EXm(b, I.spmask)
    out('def P : Prm :=')
    out(f'  {{ m := {shared}.m, b := {b}, K := {lit(I.K)}, T := {shared}.T, bw := {shared}.bw, t := {I.t},')
    out(f'    RkM := {shared}.RkM, s0 := {S[0]}, s1 := {S[1]}, s2 := {S[2]}, s3 := {S[3]}, s4 := {S[4]},')
    out(f'    F := {fin_set(I.F)}, Sp := {fin_set(I.Sp)}, rj := [{", ".join(map(str, I.rj))}],')
    out(f'    Vt := {lit(Vt)}, vb := {vb}, Bt := {lit(Bt)}, B6 := {lit(B6)}, spx := {lit(spx)} }}')
    n = len(I.ents)
    for idx, (r, fl) in enumerate(I.ents):
        ez = EXm(b, okm[r]); em = EXm(b, F30 & ~okm[r])
        p = pkv(b, I.T[r]); Rv = pkv(b, I.rest[idx])
        nz = EXm(b, I.notin[r])
        ys = [EXm(b, F30 if al(r, jj) else I.notin[r]) for jj in S]
        pa = I.full & ~(1 << I.rj.index(r)) if r in I.rj else I.full
        lv = EXm(b, I.lv[idx])
        out(f'def e{idx} : Ent := ⟨{r}, {fl}, {lit(ez)}, {lit(em)}, {lit(p)}, {lit(Rv)}, {lit(nz)}, ' +
            ', '.join(lit(y) for y in ys) + f', {pa}, {lit(lv)}⟩')
    out(f'def D{n} : List Ent := []')
    for idx in range(n - 1, -1, -1):
        out(f'def D{idx} : List Ent := e{idx} :: D{idx + 1}')
    E0 = EXm(b, F30); Sw0 = pkv(b, [2 * I.bw[k] for k in range(NC)])
    out(f'def st0 : St := ⟨{lit(E0)}, {lit(Sw0)}, {lit(E0)}, {lit(E0)}, {lit(E0)}, {lit(E0)}, {lit(E0)}, {lit(E0)}, {I.full}, []⟩')
    out('set_option maxRecDepth 100000')
    out('theorem hG : Good P := by decide +kernel')
    out('theorem hwf : WF P D0 := by decide +kernel')
    out('theorem hI : Init P st0 := by decide +kernel')
    out('theorem hcov : ∀ i : Fin 25, i ∈ D0.map Ent.r := by decide +kernel')
    decls = []; stats = {'leaves': 0, 'maxleaf': 0, 'nodes': 0}
    def build(idx, st, path, sname):
        nm = 'p' + (path or 'root')
        cnt = I.count(idx, st)
        if path == '': stats['nodes'] = cnt
        typ = f'Sound P D{idx} {sname}'
        if idx == n or cnt <= limit or I.pruned(idx, st):
            stats['leaves'] += 1; stats['maxleaf'] = max(stats['maxleaf'], cnt)
            pf = 'sorry' if stub else 'main hG _ _ (by decide +kernel)'
            decls.append(f'set_option maxHeartbeats 0 in\n-- {cnt} nodes\ntheorem t_{nm} : {typ} :=\n  {pf}')
            return
        r, fl = I.ents[idx]
        ci, ce = I.children(idx, st)
        if fl == 2:
            hin = 'Or.inl rfl'
        elif ci is None:
            hin = 'Or.inr (Or.inl (by decide +kernel))'
        else:
            decls.append(f'def s_p{path}1 : St := inc e{idx} {sname}')
            build(idx + 1, ci, path + '1', f's_p{path}1')
            hin = f'Or.inr (Or.inr t_p{path}1)'
        if ce is None:
            hex_ = 'Or.inl ⟨by decide, by decide +kernel⟩'
        else:
            decls.append(f'def s_p{path}0 : St := exc e{idx} {sname}')
            build(idx + 1, ce, path + '0', f's_p{path}0')
            hex_ = f'Or.inr t_p{path}0'
        decls.append(f'theorem t_{nm} : {typ} :=\n  node_sound hG e{idx} D{idx + 1} {sname}\n    ({hin})\n    ({hex_})')
    build(0, I.root(), '', 'st0')
    L.extend(decls)
    out('theorem cls : ∀ V : Finset (Fin 25), closedU P V → (∀ i ∈ P.F, i ∉ V) →')
    out('    (∀ k ∈ P.Sp, ¬ AG25C.colP P.m V k) → Wt P V < Vf P.Vt P.vb (patR V P.rj) :=')
    out('  root D0 st0 hI hcov hwf t_proot')
    out(f'end {ns}\n')
    return L, stats, vb, Vt

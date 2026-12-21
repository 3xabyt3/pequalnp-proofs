#!/usr/bin/env python3
"""covlist_gen.py: complete Lean proof for the AG25 "rows {1,3,7}" cover-list units (python3 -I).

Usage: python3 -I covlist_gen.py MAIN.lean CERT.npy|auto OUT.lean [--scale K ...] [--limit N] [--stub] [--simonly]

Shapes (statement checked verbatim against template_a.txt / template_b.txt; fails loudly otherwise):
  a: split children of 7f28ba477a41: `... (24 ∉ D ∧ 28 ∈ D) → X ∉ D → ∃ w b h, Σ_S h < total ∧ list bounds`
     (X ∈ {4, 7, 12}; D is then {4,7,12,28} minus X).
  b: 9e21089d0e79 / f8344ed6a8c3 line: `∀ d ∈ S, d = D → ∃ w b h g, Σh + 1*g < total ∧ list bounds ∧ ∀ X nonempty
     closed, p 4 X ≤ g`.
CERT: real LP vector (numpy .npy): residual cells (i,k), column-major with i ascending, then b_0..b_29
  (shape b: then h (5) and g, ignored). Integers: w = floor(K x), b = floor(K x_b); the generator recomputes
  h_j (= exact worst covering list per class via the superset-max table V_j) and g (shape b) and checks
  Σh (+g) < total exactly; it tries each --scale in turn (default 1e4 1e5 1e6).
Proof: per class j a pattern-capped closure DFS (CovDfs.lean: AG25L.dfs/main/root) proves
  Wt X < V_j(pattern of X ∩ R j) for every closed X with S ∩ cols X = {j}; V_j monotone (monoChk) and
  tri2/tri3 (CovPat.lean) bound every covering list; glue (G namespace) maps the statement's let-chain.
"""
import sys, os, re, argparse, subprocess, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from covgen import *

def die(msg):
    sys.exit('covlist_gen.py: FAIL: ' + msg)

ap = argparse.ArgumentParser()
ap.add_argument('main'); ap.add_argument('cert'); ap.add_argument('out')
ap.add_argument('--scale', type=float, nargs='*', default=[1e4, 1e5, 1e6])
ap.add_argument('--limit', type=int, default=30000)
ap.add_argument('--stub', action='store_true', help='leaf theorems by sorry (glue test only)')
ap.add_argument('--gsearch', type=int, default=40, help='random swap steps on the g-bound row order')
ap.add_argument('--simonly', action='store_true', help='checks and DFS simulation only, no output')
a = ap.parse_args()

# ---------------- statement shape ----------------
src = open(a.main).read()
mm = re.fullmatch(r'import Mathlib\n\ntheorem (OG\.S[0-9A-Za-z.]+) : (.*) := by\n  sorry\n*', src, re.S)
if not mm:
    die('Main.lean is not "import Mathlib / theorem OG.S… : STATEMENT := by sorry"')
NAME, STMT = mm.group(1), mm.group(2)
tA = open(os.path.join(HERE, 'template_a.txt')).read()
tB = open(os.path.join(HERE, 'template_b.txt')).read()
shape = None
SHC = False  # shape c (w2, d855e755eabc): shape a with '(24 ∉ D ∧ 28 ∉ D) →' and no 'X ∉ D', so D = {4, 7, 12}
if STMT == tA.replace('(24 ∉ D ∧ 28 ∈ D) → @X@ ∉ D →', '(24 ∉ D ∧ 28 ∉ D) →'):
    shape, SHC, XOUT = 'a', True, None
for x in (4, 7, 12):
    if STMT == tA.replace('@X@', str(x)):
        shape, XOUT = 'a', x
for dd in S:
    if STMT == tB.replace('@D@', str(dd)):
        shape, DD = 'b', dd
if shape is None:
    import difflib
    best = min([tA.replace('@X@', '12'), tB.replace('@D@', '28')],
               key=lambda t: -difflib.SequenceMatcher(None, t, STMT).ratio())
    d = '\n'.join(list(difflib.unified_diff(best.splitlines(), STMT.splitlines(), 'template', 'task',
                                            lineterm=''))[:40])
    die('statement matches neither template (a: X ∉ D child of 7f28ba477a41, b: d = D line):\n' + d)
if shape == 'a':
    Dset = [4, 7, 12] if SHC else sorted({4, 7, 12} - {XOUT}) + [28]
    Ls = {j: (2 if j in Dset else 3) for j in S}
    print(f'{NAME}: shape a, {XOUT} ∉ D, D = {Dset}', file=sys.stderr)
else:
    Ls = {j: (3 if j == DD else 2) for j in S}
    print(f'{NAME}: shape b, d = {DD}', file=sys.stderr)
LETS = STMT.split('\n')

# ---------------- certificate → integers, exact checks ----------------
import numpy as np
if a.cert == 'auto':
    key = f'a_D{"_".join(map(str, Dset))}' if shape == 'a' else f'b_d{DD}'
    a.cert = os.path.join(HERE, 'certs', key + '.npy')
    if not os.path.exists(a.cert):
        die(f'no stored certificate {key}.npy in certs/ (solve the LP first: see README)')
    print(f'certificate {a.cert}', file=sys.stderr)
x = np.load(a.cert)
cells = [(i, k) for k in range(NC) for i in R[k]]
nx = len(cells) + NC
if shape == 'a' and len(x) != nx:
    die(f'certificate length {len(x)}, expected {nx} (cells + 30 b)')
if shape == 'b' and len(x) not in (nx, nx + 6):
    die(f'certificate length {len(x)}, expected {nx} or {nx + 6}')
if (x < -1e-9).any():
    die('certificate has negative entries')

def integerize(K):
    T = [[0] * NC for _ in range(NR)]
    for n, (i, k) in enumerate(cells):
        T[i][k] = int(np.floor(K * x[n] + 1e-9))
    bw = [int(np.floor(K * x[len(cells) + k] + 1e-9)) for k in range(NC)]
    return T, bw

t0 = time.time()
found = None
for K in a.scale:
    T, bw = integerize(K)
    tot = total(T, bw)
    Vs, Hs = {}, {}
    for j in S:
        Vs[j] = vtable(T, bw, 3, j)
        mx = list_max(Vs[j], 12, Ls[j])
        if mx is None:
            die(f'class {j}: no covering list exists (h_j can be 0; not handled)')
        Hs[j] = mx + Ls[j]
    hs = {j: Hs[j] - Ls[j] for j in S}
    g = None
    if shape == 'b':
        g = max(weight(T, bw, 4, p) for p, l in closed_sets())
        if weight(T, bw, 4, 0) > g:
            die('empty row set has weight above g: nonempty mode not implemented')
    lhs = sum(hs.values()) + (g or 0)
    print(f'scale {K:g}: total {tot}, Σh {sum(hs.values())}' + (f', g {g}' if g is not None else '') +
          f', margin {tot - lhs}', file=sys.stderr)
    if lhs < tot:
        found = K
        break
if found is None:
    die('no scale gives Σh (+g) < total')
print(f'h = {hs}' + (f', g = {g}' if g is not None else '') + f'  ({time.time() - t0:.0f} s)', file=sys.stderr)

# ---------------- DFS + cover-check simulation ----------------
insts = {}
est = 0
for j in S:
    I = Inst(T, bw, 3, j, Vs[j])
    n = I.count(0, I.root())
    ok, tn = tri_count(Vs[j], Hs[j], Ls[j])
    if not ok:
        die(f'tri check fails for class {j}')
    insts[j] = I
    est += n
    print(f'class {j}: L {Ls[j]}, H {Hs[j]}, dfs nodes {n}, cover-check nodes {tn}', file=sys.stderr)
gI = None
if shape == 'b':
    gV = [g + 1] * 4096
    def g_inst(order):
        I = Inst(T, bw, 4, None, gV, ents=[(i, 1) for i in order])
        I.rj = R[S[0]]; I.full = 4095
        return I
    order = sorted(range(NR), key=lambda i: -sum(T[i]))
    gI = g_inst(order); n = gI.count(0, gI.root())
    import random
    rnd = random.Random(1)
    for it in range(a.gsearch):
        c = order[:]; p, q = rnd.sample(range(NR), 2); c[p], c[q] = c[q], c[p]
        I2 = g_inst(c); n2 = I2.count(0, I2.root())
        if n2 < n:
            order, gI, n = c, I2, n2
    est += n
    print(f'g-bound dfs nodes {n} (order {order})', file=sys.stderr)
print(f'total dfs nodes {est} (≈ {est / 1000:.0f} s kernel at ~1000 nodes/s)', file=sys.stderr)
if a.simonly:
    sys.exit(0)

# ---------------- Lean ----------------
out = []
for f in ('../closure/Closure.lean', 'CovPat.lean', 'CovDfs.lean'):
    out.append(open(os.path.join(HERE, f)).read().rstrip() + '\n')
out += shared_lean('CL', T, bw)
stats = {}
for j in S:
    Ls_, st, vb, Vt = emit_inst(insts[j], f'C{j}', 'CL', limit=a.limit, stub=a.stub)
    out += Ls_
    stats[j] = st
if gI is not None:
    Ls_, st, vb, Vt = emit_inst(gI, 'Cg', 'CL', limit=a.limit, stub=a.stub)
    out += Ls_
    stats['g'] = st
print('leaf theorems: ' + ', '.join(f'{k}: {v["leaves"]} (max {v["maxleaf"]})' for k, v in stats.items()),
      file=sys.stderr)

def upto(prefix):
    """statement let-lines up to (and including) the definition starting with `prefix`"""
    for n, l in enumerate(LETS):
        if l.startswith(prefix):
            e = n + 1
            while e < len(LETS) and not LETS[e].startswith('let ') and not LETS[e].startswith('∀'):
                e += 1
            return '\n'.join(LETS[:e])
    die('let line not found: ' + prefix)

HVl = [0] * NC
for j in S: HVl[j] = hs[j]
G = []
g_ = G.append
g_('namespace G\nopen AG25L\n')
g_('set_option maxRecDepth 100000\n')
if shape == 'a':
    nmC, nmR = 'C', 'R'
else:
    nmC, nmR = 'cols', 'D'
g_(f'def Sst : Finset (Fin 30) := {upto("let S :=")}\nS\n')
g_(f'def Rst : Fin 30 → Finset (Fin 25) := {upto("let " + nmR + " :=")}\n{nmR}\n')
g_(f'def Cst : Finset (Fin 25) → Finset (Fin 30) := {upto("let " + nmC + " :=")}\n{nmC}\n')
if shape == 'a':
    g_(f'def ust : Fin 30 → Finset (Fin 25) → ℕ := {upto("let u :=")}\nu\n')
else:
    g_(f'def ust : ℕ → Fin 30 → Finset (Fin 25) → ℕ := {upto("let u :=")}\nu\n')
g_('def RkF (k : ℕ) : Finset (Fin 25) := Finset.univ.filter fun i => (CL.RkM.getD k 0).testBit i.val = true')
g_(f'def HV : List ℕ := [{",".join(map(str, HVl))}]\n')
g_('theorem S_eq : Sst = {4, 7, 12, 24, 28} := by decide +kernel')
g_('theorem R_eq : ∀ k : Fin 30, Rst k = RkF k.val := by decide +kernel\n')
UT = 'ust k X' if shape == 'a' else 'ust t k X'
g_(f'''/-- the statement's u is the model's uM -/
theorem u_eq (P : Prm) (h1 : P.RkM = CL.RkM) (h2 : P.m = CL.m)
    (hs : P.s0 = 4 ∧ P.s1 = 7 ∧ P.s2 = 12 ∧ P.s3 = 24 ∧ P.s4 = 28) {'' if shape == 'a' else '(t : ℕ) '}(ht : P.t = {'3' if shape == 'a' else 't'})
    (k : Fin 30) (X : Finset (Fin 25)) : {UT} = uM P k.val X := by
  have hR : Rst k = Rk P k.val := by rw [R_eq k]; simp only [RkF, Rk, h1]
  have hZ : (∃ j ∈ Sst, ∀ i ∈ Rst k, i ∈ X ∨ (CL.m.getD i.val 0).testBit j.val = false) ↔
      Z3c P k.val X := by
    rw [S_eq, hR]
    obtain ⟨a0, a1, a2, a3, a4⟩ := hs
    simp only [Z3c, AG25C.okN, h2, a0, a1, a2, a3, a4, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    rfl
  show (if Rst k ⊆ X then 6 else if (∃ j ∈ Sst, ∀ i ∈ Rst k, i ∈ X ∨
    (CL.m.getD i.val 0).testBit j.val = false) then {'3' if shape == 'a' else 't'} else 2) = _
  unfold uM
  rw [ht]
  by_cases ha : Rk P k.val ⊆ X
  · rw [if_pos (hR ▸ ha), if_pos ha]
  · rw [if_neg (by rwa [hR]), if_neg ha]
    by_cases hb : Z3c P k.val X
    · rw [if_pos (hZ.2 hb), if_pos hb]
    · rw [if_neg (fun h => hb (hZ.1 h)), if_neg hb]
''')
PS = ('fun X => ∑ k ∈ Cst X, ((∑ i ∈ X, CL.T i k.val) + ust k X * CL.bw k.val)' if shape == 'a' else
      'fun X => ∑ k ∈ Cst X, ((∑ i ∈ X, CL.T i k.val) + ust t k X * CL.bw k.val)')
PSX = PS.split(' => ', 1)[1]
g_(f'''theorem p_eq (P : Prm) (h1 : P.RkM = CL.RkM) (h2 : P.m = CL.m)
    (hs : P.s0 = 4 ∧ P.s1 = 7 ∧ P.s2 = 12 ∧ P.s3 = 24 ∧ P.s4 = 28) {'' if shape == 'a' else '(t : ℕ) '}(ht : P.t = {'3' if shape == 'a' else 't'})
    (hT : P.T = CL.T) (hb : P.bw = CL.bw) (X : Finset (Fin 25)) :
    {PSX} = Wt P X := by
  show _ = ∑ k ∈ AG25C.colsF P.m X, ((∑ i ∈ X, P.T i k.val) + uM P k.val X * P.bw k.val)
  rw [h2, hT, hb]
  apply Finset.sum_congr rfl
  intro k _
  rw [u_eq P h1 h2 hs {'' if shape == 'a' else 't '}ht k X]
''')
g_('''theorem tot_lt : (∑ j ∈ Sst, HV.getD j.val 0) + @G@ <
    ∑ k : Fin 30, if (Rst k).Nonempty then (∑ i ∈ Rst k, CL.T i k.val) + 6 * CL.bw k.val else 0 := by
  rw [S_eq]; simp only [R_eq]; decide +kernel
'''.replace(' + @G@', '' if shape == 'a' else f' + 1 * {g}'))
PSX = PS.split(' => ', 1)[1]
AL = 'fun (i : Fin 25) (j : Fin 30) => (CL.m.getD i.val 0).testBit j.val = false'
for j in S:
    L = Ls[j]; P = f'C{j}.P'; Hj = Hs[j]
    I = insts[j]
    g_(f'theorem tri_{j} : {"tri2" if L == 2 else "tri3"} (Vf {P}.Vt {P}.vb) {Hj} 12 0 0 {"" if L == 2 else "0 "}= true := by\n  decide +kernel\n')
    g_(f'''theorem hyps_{j} (X : Finset (Fin 25)) (h : Sst ∩ Cst X = {{({j} : Fin 30)}}) :
    (∀ i ∈ {P}.F, i ∉ X) ∧ (∀ k ∈ {P}.Sp, ¬ AG25C.colP {P}.m X k) := by
  have hj : ({j} : Fin 30) ∈ Sst ∩ Cst X := by rw [h]; exact Finset.mem_singleton_self _
  have hall : ∀ i ∈ X, (CL.m.getD i.val 0).testBit {j} = false :=
    fun i hi => (Finset.mem_filter.1 (Finset.mem_inter.1 hj).2).2 i hi
  have hFb : ∀ i ∈ {P}.F, (CL.m.getD i.val 0).testBit {j} = true := by decide +kernel
  have hSp : {P}.Sp = {fin_set(I.Sp)} := rfl
  constructor
  · intro i hi hiX
    have hb := hFb i hi
    rw [hall i hiX] at hb
    exact absurd hb (by decide)
  · intro k hk hc
    rw [hSp] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hk30 : k < 30 := by omega
    have hm : (⟨k, hk30⟩ : Fin 30) ∈ Sst ∩ Cst X := by
      rw [Finset.mem_inter, S_eq]
      refine ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => hc i hi⟩⟩
      rcases hk with rfl | rfl | rfl | rfl <;> simp [Fin.ext_iff]
    rw [h, Finset.mem_singleton, Fin.ext_iff] at hm
    simp only [Fin.val_ofNat] at hm
    omega
''')
    Xs = ['X1', 'X2'] if L == 2 else ['X1', 'X2', 'X3']
    lst = '[' + ', '.join(Xs) + ']'
    if shape == 'a':
        hyp_t = f'(hX : ∀ X ∈ t, Sst ∩ Cst X = {{({j} : Fin 30)}} ∧ ∀ i, (∀ k ∈ Cst X, ({AL}) i k) → i ∈ X)'
        tstat = f'(t.map ({PS})).sum ≤ HV.getD {j} 0'
        pe = 'p_eq ' + P + ' rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl'
    else:
        hyp_t = f'(hX : ∀ X ∈ t, Sst ∩ Cst X = {{({j} : Fin 30)}} ∧ ∀ i, (∀ k ∈ Cst X, ({AL}) i k) → i ∈ X)'
        tstat = f'(t.map ({PS.replace("ust t", "ust 3")})).sum ≤ HV.getD {j} 0'
        pe = 'p_eq ' + P + ' rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ 3 rfl rfl rfl'
    cov = ' ∨ '.join(f'(patR {X} {P}.rj).testBit n = true' for X in Xs)
    rc = ' | '.join(['rfl'] * L)
    branches = '\n'.join(
        f'    · exact {"Or.inr (" * n}{"Or.inl " if n < L - 1 else ""}((patR_testBit _ _ _).2 ⟨hn\', hiX⟩){")" * n}'
        for n in range(L))
    g_(f'''theorem list_{j} (t : List (Finset (Fin 25))) (hl : t.length = {L})
    {hyp_t}
    (hc : ∀ i ∈ Rst {j}, ∃ X ∈ t, i ∈ X) :
    {tstat} := by
  obtain ⟨{", ".join(Xs)}, rfl⟩ := List.length_eq_{"two" if L == 2 else "three"}.1 hl
  have wb : ∀ X ∈ {lst}, Wt {P} X < Vf {P}.Vt {P}.vb (patR X {P}.rj) := by
    intro X hXt
    obtain ⟨h1, h2⟩ := hX X hXt
    obtain ⟨hF, hSp⟩ := hyps_{j} X h1
    exact C{j}.cls X h2 hF hSp
  have hrj : ∀ i ∈ {P}.rj, i ∈ Rst {j} := by rw [R_eq]; decide +kernel
  have hlen : {P}.rj.length = 12 := rfl
  have hcov : ∀ n < 12, {cov} := by
    intro n hn
    have hn' : n < {P}.rj.length := by rw [hlen]; exact hn
    obtain ⟨X, hXt, hiX⟩ := hc _ (hrj _ (List.getElem_mem hn'))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hXt
    rcases hXt with {rc}
{branches}
  have hp : ∀ X, patR X {P}.rj < 2 ^ 12 := fun X => hlen ▸ patR_lt X {P}.rj
  have key := cover{L} C{j}.hG.2.2.2.2.2.2.2.2 tri_{j} {" ".join(f"(hp {X})" for X in Xs)}
    {" ".join(f"(wb {X} (by simp))" for X in Xs)} hcov
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [{", ".join(f"{pe} {X}" for X in Xs)}]
  have hH : HV.getD {j} 0 = {hs[j]} := rfl
  omega
''')
if shape == 'b':
    PG = 'Cg.P'
    g_(f"""theorem gbound (X : Finset (Fin 25))
    (hcl : ∀ i, (∀ k ∈ Cst X, ({AL}) i k) → i ∈ X) :
    {PSX.replace("ust t", "ust 4")} ≤ {g} := by
  rw [p_eq {PG} rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ 4 rfl rfl rfl]
  have hF : {PG}.F = ∅ := rfl
  have hSp : {PG}.Sp = ∅ := rfl
  have h := Cg.cls X hcl (by rw [hF]; simp) (by rw [hSp]; simp)
  have hlen : {PG}.rj.length = 12 := rfl
  have hq : ∀ q < 2 ^ 12, Vf {PG}.Vt {PG}.vb q = {g + 1} := by decide +kernel
  have := hq _ (hlen ▸ patR_lt X {PG}.rj)
  omega
""")
g_('end G\n')
out += G

# ---------------- main theorem ----------------
if shape == 'a':
    hsub_cases = 'rcases hxS with rfl | rfl | rfl | rfl | rfl <;> simp_all'
    case_lines = '\n'.join(
        f'  · exact G.list_{j} t (by rw [hlen, hDe]; decide) hXt hcov' for j in S)
    out.append(f'''theorem {NAME} : {STMT} := by
  intro M T allowed A rows B S C R u D hDS hD3 hD{'' if SHC else ' hX'}
  have hS : S = {{4, 7, 12, 24, 28}} := G.S_eq
  have hDe : D = {{{", ".join(map(str, Dset))}}} := by
    have hsub : D ⊆ {{{", ".join(map(str, Dset))}}} := by
      intro x hx
      have hxS := hDS hx
      rw [hS] at hxS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
      {hsub_cases}
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hD3]; decide)
  refine ⟨fun i k => CL.T i k.val, fun k => CL.bw k.val, fun j => G.HV.getD j.val 0, ?_, ?_⟩
  · exact G.tot_lt
  intro j hj t hlen hXt hcov
  rw [hS] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
{case_lines}
''')
else:
    case_lines = '\n'.join(
        f'    · exact G.list_{j} l (by rw [hlen]; decide) hX hcov' for j in S)
    out.append(f"""theorem {NAME} : {STMT} := by
  intro M T allowed A rows B S cols I J U D closed u d hd hdd
  subst hdd
  have hS : S = {{4, 7, 12, 24, 28}} := G.S_eq
  refine ⟨fun i k => CL.T i k.val, fun k => CL.bw k.val, fun j => G.HV.getD j.val 0, {g}, ?_⟩
  intro p
  refine ⟨?_, ?_, ?_⟩
  · exact G.tot_lt
  · intro j hj l hlen hX hcov
    rw [hS] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
{case_lines}
  · intro X _ hcl
    exact G.gbound X hcl
""")

open(a.out, 'w').write('\n'.join(out) + '\n')
chk = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'lib', 'check_hex.py'), a.out])
if chk.returncode != 0:
    die('output has a hex-like run longer than 16 characters')
print(f'wrote {a.out} ({os.path.getsize(a.out) // 1000} kB)', file=sys.stderr)

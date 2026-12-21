#!/usr/bin/env python3
"""mcq_gen.py: multi-table closure proofs with a LOAD WINDOW (AG25QW, MultiQW.lean).

K tables T k with caps cap k, plus one window table Wq (nonnegative integers, usually 0/1) with cap QCAP.
Proves (namespace NAME):
  NAME.closure_le_q : ∀ V, closedA m A V → (∀ i ∈ F, i ∉ V) → load m Wq V ≤ QCAP →
                      ∀ k < NK, load m (T k) V ≤ cap k
  NAME.closure_sum_q k hk w hw V hV hF hq s hs : ∑ e ∈ s, w e ≤ cap k       (s ⊆ V ×ˢ colsF m V, w ≤ T k)
  (Wq 0/1 only) NAME.qcells, NAME.hqcells, NAME.closure_le_qc : … → (qcells ∩ V ×ˢ colsF m V).card ≤ QCAP → …
  NAME.closed_plain / closed_sub (plain), closed_rel (forced), closed_out (out)
i.e. closed sets whose Wq-load exceeds QCAP are free to exceed the caps.

Run with python3 -I.  Usage:
  mcq_gen.py (--weights W0.json,... | --wlist LIST.txt | --wpack ALL.json) (--cap N | --caps N0,N1,...)
             --qweights Q.json --qcap N --out OUT.lean [--variant plain|rel18|forced:a,b|out:a,b] [--ns NAME]
             [--limit NODES] [--tail TAIL.lean] [--order r0,...] [--cbits C] [--async] [--simonly] [--stats] [--stub]
Variants: plain (A = all rows, F = ∅); forced:a,b / rel18 (= forced:18): rows of F out of V, closure for the
others (A = univ \\ F); out:a,b: V closed in the FULL sense (A = univ) and the rows a,b not in V (e.g. out:1 =
"closed w with 1 ∉ w").  Rows of F are left out of the DFS entry list; for out:… they start as excluded
closure rows (X = XL m b [a,b]), so the closure condition of those rows still prunes.
Tables are packed as NK+1 tables of AG25V.TV PR c (NK+1) (table NK = Wq, cap NK = QCAP).
DFS = AG25M.dfsM with the inner prune on the real tables only (mask HM) and at a full leaf (V = I):
accept if load Wq I > QCAP (mask HQ), else the real-table test.  Window prunes at inner nodes: none.
"""
import json, os, sys, argparse, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
AG = os.path.dirname(HERE)
CLO = os.path.join(HERE, 'lib')
MCL = os.path.join(HERE, 'lib')
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
Z = [F30 & ~x for x in M]
MM = [F30 & x for x in M]

ap = argparse.ArgumentParser()
ap.add_argument('--weights')
ap.add_argument('--wlist')
ap.add_argument('--wpack')
ap.add_argument('--cap', type=int)
ap.add_argument('--caps')
ap.add_argument('--qweights', required=True, help='window table JSON {"i,j": v}')
ap.add_argument('--qcap', type=int, required=True)
ap.add_argument('--out', required=True)
ap.add_argument('--variant', default='plain')
ap.add_argument('--ns', default='Inst')
ap.add_argument('--limit', type=int, help='max DFS nodes per leaf theorem (default min(20000, 2500000 // K))')
ap.add_argument('--tail')
ap.add_argument('--order')
ap.add_argument('--cbits', type=int)
ap.add_argument('--async', dest='asyncok', action='store_true')
ap.add_argument('--simonly', action='store_true')
ap.add_argument('--stub', action='store_true', help='leaf theorems by sorry (glue test only)')
ap.add_argument('--stats', action='store_true')
a = ap.parse_args()


def rdtab(tb):
    W = [[0] * 30 for _ in range(25)]
    for key, v in tb.items():
        i, j = map(int, key.split(','))
        assert 0 <= i < 25 and 0 <= j < 30 and int(v) == v and v >= 0, (key, v)
        W[i][j] = int(v)
    return W


if a.wpack:
    tabs = json.load(open(a.wpack))
else:
    files = [l.strip() for l in open(a.wlist) if l.strip()] if a.wlist else a.weights.split(',')
    tabs = [json.load(open(fn)) for fn in files]
NK = len(tabs)
assert NK >= 1
Ws = [rdtab(tb) for tb in tabs]
WQ = rdtab(json.load(open(a.qweights)))
QCAP = a.qcap
assert QCAP >= 0
if a.limit is None:
    a.limit = min(20000, 2500000 // NK)
if a.caps:
    caps = [int(x) for x in a.caps.split(',')]
else:
    assert a.cap is not None, '--cap or --caps'
    caps = [a.cap] * NK
assert len(caps) == NK and all(c >= 0 for c in caps)

OUTV = False
if a.variant == 'plain':
    Fs = set()
elif a.variant == 'rel18':
    Fs = {18}
elif a.variant.startswith('forced:'):
    Fs = {int(x) for x in a.variant[7:].split(',') if x}
elif a.variant.startswith('out:'):
    Fs = {int(x) for x in a.variant[4:].split(',') if x}
    OUTV = True
else:
    sys.exit('unknown variant')
assert all(0 <= x < 25 for x in Fs)
Lout = sorted(Fs) if OUTV else []

ALLW = Ws + [WQ]           # table NK = window table
NT = NK + 1
capsA = caps + [QCAP]
mx = max(max(max(r) for r in W) for W in ALLW)
cb = a.cbits if a.cbits else max(1, mx.bit_length())
assert mx < (1 << cb), f'largest cell {mx} needs more than --cbits {cb}'
d = cb + 10
w = cb + 11
q = NT + 1
b = w * q
KM = (1 << b) - 1
C = sum(((1 << d) - 1 - min(capsA[k], (1 << d) - 1)) << (k * w) for k in range(NT))
H = sum((1 << d) << (k * w) for k in range(NT))
HM = sum((1 << d) << (k * w) for k in range(NK))
HQ = (1 << d) << (NK * w)
def cellv(i, j): return sum(ALLW[k][i][j] << (k * w) for k in range(NT))
def pk(i): return sum(cellv(i, j) << (b * j) for j in range(30))
def ex(mask): return sum(KM << (b * j) for j in range(30) if mask >> j & 1)
PRo = [pk(i) for i in range(25)]
gF = sum((((1 << w) - 1) if k + 1 == q else ((1 << cb) * ((1 << (w - cb)) - 1))) << (w * k) for k in range(q))
G = sum(gF << (b * j) for j in range(30))
assert all(p & G == 0 and p < (1 << (b * 30)) for p in PRo)

rowtot = [sum(sum(W[i]) for W in Ws) for i in range(25)]
rows_in = [i for i in range(25) if i not in Fs]
if a.order:
    order = [int(x) for x in a.order.split(',') if int(x) not in Fs]
    assert sorted(order) == rows_in
else:
    order = sorted(rows_in, key=lambda i: (-rowtot[i], i))
NE = len(order)
ents = []
for k, r in enumerate(order):
    ents.append(dict(r=r, fl=0, ez=ex(Z[r]), em=ex(MM[r]), p=PRo[r], R=sum(PRo[i] for i in order[k:])))
E0 = ex(F30)

sys.setrecursionlimit(100000)
def anyZ(c, X): return any(c & x == 0 for x in X)
sizes = {}
import numpy as np
Wn = np.array([[[ALLW[k][i][j] for j in range(30)] for k in range(NT)] for i in range(25)], dtype=np.int64)
capn = np.array(caps, dtype=np.int64)
Rn = [Wn[order[k:]].sum(0) for k in range(NE)]
IDX = {}
STATS = [0, 0, 0, 0, 0]   # inner nodes, live sum, max live, leaves with q ≤ QCAP, leaves with q > QCAP
def cidx(c):
    v = IDX.get(c)
    if v is None:
        v = IDX[c] = np.array([j for j in range(30) if c >> j & 1], dtype=np.int64)
    return v
def okn(T, c):
    ix = cidx(c)
    return bool((T[:NK, ix].sum(1) <= capn).all())
def qload(T, c):
    return int(T[NK, cidx(c)].sum())
X0 = [MM[r] for r in Lout]
def simn(k, c, S, X, path=''):
    """numpy simulation of AG25QW.dfsQW (same decisions; fields never overflow, by Good)"""
    if k == NE:
        sizes[path] = 1
        if qload(S, c) > QCAP:
            STATS[4] += 1
            return (True, 1)
        STATS[3] += 1
        return (okn(S, c), 1)
    e = ents[k]; r = e['r']
    T = S + Rn[k]
    if okn(T, c):
        sizes[path] = 1
        return (True, 1)
    if a.stats:
        live = int((T[:NK, cidx(c)].sum(1) > capn).sum())
        STATS[0] += 1; STATS[1] += live; STATS[2] = max(STATS[2], live)
    nn = 1
    c1 = c & Z[r]
    if anyZ(c1, X):
        ok1 = True
    else:
        ok1, n1 = simn(k + 1, c1, S + Wn[r], X, path + '1'); nn += n1
    if not ok1:
        return (False, nn)
    if c & MM[r] == 0:
        ok2 = True
    else:
        ok2, n2 = simn(k + 1, c, S, [MM[r]] + X, path + '0'); nn += n2
    sizes[path] = nn
    return (ok2, nn)

ok, total_nodes = simn(0, F30, np.zeros((NT, 30), dtype=np.int64), X0)
print(f'NK={NK} (+1 window table) cbits={cb} d={d} w={w} b={b} qcap={QCAP} caps={min(caps)}..{max(caps)} '
      f'max cell={mx} variant={a.variant} order={order}', file=sys.stderr)
print(f'dfsQW result {ok}, nodes {total_nodes}, full leaves: q<=QCAP {STATS[3]}, q>QCAP {STATS[4]}', file=sys.stderr)
if a.stats and STATS[0]:
    print(f'live tables per inner node: mean {STATS[1] / STATS[0]:.1f} of {NK}, max {STATS[2]}', file=sys.stderr)
if not ok:
    sys.exit('DFS fails: some closed V with load Wq <= QCAP is over a cap (or the bound is too weak)')
if a.simonly:
    sys.exit(0)

out = []
def L(s): out.append(s)
def hx(n):
    """hex literal with '_' every 16 digits (hub screen: no hex run longer than 16)"""
    if n < 10 ** 9:
        return str(n)
    h = format(n, 'x')
    parts = []
    while h:
        parts.append(h[-16:]); h = h[:-16]
    return '0x' + '_'.join(reversed(parts))
L(open(os.path.join(CLO, 'ClosureF.lean')).read().rstrip() + '\n')   # kernel-speed libs (2026-12-19)
L(open(os.path.join(CLO, 'multi_ClosureF.lean')).read().rstrip() + '\n')
L(open(os.path.join(MCL, 'MultiV.lean')).read().rstrip() + '\n')
L(open(os.path.join(HERE, 'MultiQWF.lean')).read().rstrip() + '\n')
ns = a.ns
if not a.asyncok:
    L('-- check the leaf theorems one at a time (kernel memory is per theorem; parallel leaves add up)')
    L('set_option Elab.async false\n')
L(f'namespace {ns}\nopen AG25C AG25M AG25V AG25QW\n')
L(f'def m : List ℕ := {json.dumps(M).replace(" ", "")}')
L('set_option maxRecDepth 100000')
L(f'def c : ℕ := {cb}\ndef NK : ℕ := {NK}\ndef d : ℕ := {d}\ndef b : ℕ := {b}')
for i in range(25):
    L(f'def P{i} : ℕ := {hx(PRo[i])}')
L('def PR : List ℕ := [' + ','.join(f'P{i}' for i in range(25)) + ']')
L('/-- table k (k < NK); table NK is the window table `Wq` -/\nabbrev T : ℕ → Fin 25 → ℕ → ℕ := TV PR c (NK + 1)')
L('/-- the window table -/\nabbrev Wq : Fin 25 → ℕ → ℕ := T NK')
L(f'def capL : List ℕ := [{",".join(hx(x) for x in capsA)}]')
L('/-- cap of table k; `cap NK = QCAP` -/\ndef cap (k : ℕ) : ℕ := capL.getD k 0')
L(f'def QCAP : ℕ := {QCAP}')
L('theorem hQCAP : cap NK = QCAP := by decide +kernel')
Fset = '∅' if not Fs else '{' + ', '.join(map(str, sorted(Fs))) + '}'
if OUTV:
    L('def A : Finset (Fin 25) := Finset.univ')
else:
    L(f'def A : Finset (Fin 25) := Finset.univ.filter fun i => i ∉ ({Fset} : Finset (Fin 25))')
L(f'def F : Finset (Fin 25) := {Fset}')
L('def Lout : List (Fin 25) := [' + ', '.join(map(str, Lout)) + ']')
L(f'def KM : ℕ := {hx(KM)}\ndef C : ℕ := {hx(C)}\ndef H : ℕ := {hx(H)}\ndef HM : ℕ := {hx(HM)}\ndef HQ : ℕ := {hx(HQ)}')
L('def G : ℕ := guardR c (c + 11) (NK + 1 + 1)')
L('def E0 : ℕ := EX b (fun _ => True)')
for k in range(NE - 1, -1, -1):
    L(f"def R{k} : ℕ := P{ents[k]['r']}" + (f" + R{k+1}" if k < NE - 1 else ''))
for k, e in enumerate(ents):
    r = e['r']
    L(f"def e{k} : Ent := ⟨{r}, {e['fl']}, EX b (fun j => okN m {r} j), EX b (fun j => ¬ okN m {r} j), P{r}, R{k}⟩")
L(f'def D{NE} : List Ent := []')
for k in range(NE - 1, -1, -1):
    L(f'def D{k} : List Ent := e{k} :: D{k+1}')
L('abbrev SW : List Ent → ℕ → ℕ → List ℕ → Prop := SoundP m b (TT d (NK + 1) T) A F (QQ m NK cap T)')
L('')
L('theorem hG : Good b d (NK + 1) KM C H cap T :=\n  good_of PR c (NK + 1) b d KM C H cap (by decide +kernel) (by decide +kernel) (by decide +kernel)'
  '\n    (by decide +kernel) (by decide +kernel)')
L('theorem hHM : HM = selM d (NK + 1) (fun k => k < NK) := by decide +kernel')
L('theorem hHQ : HQ = selM d (NK + 1) (fun k => k = NK) := by decide +kernel')
L('theorem hcov : ∀ i : Fin 25, i ∈ D0.map Ent.r ∨ i ∈ F := by decide +kernel')
L('theorem hLout : ∀ x ∈ Lout, x ∈ A ∧ x ∉ rowsF D0 := by decide +kernel')
L('theorem hwf : WF m b (TT d (NK + 1) T) A F D0 :=\n  wf_of m PR c (NK + 1) b d G A F D0 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)')
L('')

decls = []
nleaves = 0
maxleaf = 0
def build_c(k, c, X, path, Eexp, Sexp, Xexp, nn):
    global nleaves, maxleaf
    nm = 'p' + (path or 'root')
    decls.append(f'def E_{nm} : ℕ := {Eexp}\ndef S_{nm} : ℕ := {Sexp}\ndef X_{nm} : List ℕ := {Xexp}')
    typ = f'SW D{k} E_{nm} S_{nm} X_{nm}'
    if k == NE or nn <= a.limit or sizes[path] == 1:
        nleaves += 1; maxleaf = max(maxleaf, nn)
        decls.append(f'set_option maxHeartbeats 0 in\n-- {nn} nodes\n'
                     f'theorem s_{nm} : {typ} :=\n  ' +
                     ('sorry' if a.stub else 'mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)'))
        return
    e = ents[k]; r = e['r']
    c1 = c & Z[r]
    if anyZ(c1, X):
        hin = 'Or.inr (Or.inl (by decide +kernel))'
    else:
        build_c(k + 1, c1, X, path + '1', f'E_{nm} &&& e{k}.ez', f'S_{nm} + e{k}.p', f'X_{nm}', sizes[path + '1'])
        hin = f'Or.inr (Or.inr s_p{path}1)'
    if c & MM[r] == 0:
        hex_ = 'Or.inl ⟨rfl, by decide +kernel⟩'
    else:
        build_c(k + 1, c, [MM[r]] + X, path + '0', f'E_{nm}', f'S_{nm}',
                f'cond (Nat.beq e{k}.fl 0) (e{k}.em :: X_{nm}) X_{nm}', sizes[path + '0'])
        hex_ = f'Or.inr s_p{path}0'
    decls.append(f'theorem s_{nm} : {typ} :=\n  nodeQ hG e{k} D{k+1} E_{nm} S_{nm} X_{nm}\n'
                 f'    ({hin})\n    ({hex_})')

build_c(0, F30, X0, '', 'E0', '0', 'XL m b Lout', total_nodes)
for x in decls:
    L(x)
L('')
L('''/-- the window closure bound for all tables at once -/
theorem closure_le_q : ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) →
    load m Wq V ≤ QCAP → ∀ k < NK, load m (T k) V ≤ cap k := by
  intro V hV hF hq
  rw [← hQCAP] at hq
  exact rootQW D0 E0 Lout (by decide +kernel) hcov hLout hwf s_proot V hV hF hq

theorem closure_sum_q (k : ℕ) (hk : k < NK) (w : Fin 25 × Fin 30 → ℕ) (hw : ∀ e, w e ≤ T k e.1 e.2.val)
    (V : Finset (Fin 25)) (hV : closedA m A V) (hF : ∀ i ∈ F, i ∉ V) (hq : load m Wq V ≤ QCAP)
    (s : Finset (Fin 25 × Fin 30)) (hs : s ⊆ V ×ˢ colsF m V) : ∑ e ∈ s, w e ≤ cap k :=
  le_trans (sum_le_load m (T k) w hw V s hs) (closure_le_q V hV hF hq k hk)
''')
if all(v in (0, 1) for r in WQ for v in r):
    qrows = [sum(1 << j for j in range(30) if WQ[i][j]) for i in range(25)]
    L(f'/-- the window cells (Wq is 0/1): row masks -/\ndef qrow : List ℕ := {json.dumps(qrows).replace(" ", "")}')
    L('def qcells : Finset (Fin 25 × Fin 30) := Finset.univ.filter fun x => (qrow.getD x.1.val 0).testBit x.2.val')
    L('''set_option maxRecDepth 100000 in
theorem hqbits : ∀ (i : Fin 25) (j : Fin 30), Wq i j.val ≤ if (qrow.getD i.val 0).testBit j.val then 1 else 0 := by
  decide +kernel

theorem hqcells : ∀ (i : Fin 25) (j : Fin 30), Wq i j.val ≤ if (i, j) ∈ qcells then 1 else 0 := by
  intro i j
  have h : (i, j) ∈ qcells ↔ (qrow.getD i.val 0).testBit j.val = true := by simp [qcells]
  have h1 := hqbits i j
  by_cases hb : (qrow.getD i.val 0).testBit j.val = true
  · rw [if_pos (h.2 hb)]; rw [if_pos hb] at h1; exact h1
  · rw [if_neg (fun hm => hb (h.1 hm))]; rw [if_neg hb] at h1; exact h1

/-- the window as a cell count -/
theorem closure_le_qc : ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) →
    (qcells ∩ V ×ˢ colsF m V).card ≤ QCAP → ∀ k < NK, load m (T k) V ≤ cap k :=
  fun V hV hF hq => closure_le_q V hV hF (le_trans (load_le_card m Wq qcells hqcells V) hq)
''')
if a.variant == 'plain':
    L('''/-- hub form: `∀ i, (∀ j ∈ cols V, ok i j) → i ∈ V` -/
theorem closed_plain (V : Finset (Fin 25))
    (h : ∀ i : Fin 25, (∀ j ∈ colsF m V, (m.getD i.val 0).testBit j.val = false) → i ∈ V) :
    closedA m A V ∧ ∀ i ∈ F, i ∉ V :=
  ⟨fun i _ hi => h i hi, fun i hi => by simp [F] at hi⟩

/-- hub form: `∀ i, cols V ⊆ cols {i} → i ∈ V` -/
theorem closed_sub (V : Finset (Fin 25)) (h : ∀ i : Fin 25, colsF m V ⊆ colsF m {i} → i ∈ V) :
    closedA m A V ∧ ∀ i ∈ F, i ∉ V := by
  refine closed_plain V (fun i hi => h i ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq]
  exact hi j hj
''')
elif OUTV:
    L('''/-- hub form: V closed (all rows) and the rows of F not in V -/
theorem closed_out (V : Finset (Fin 25))
    (h : ∀ i : Fin 25, (∀ j ∈ colsF m V, (m.getD i.val 0).testBit j.val = false) → i ∈ V)
    (hF : ∀ i ∈ F, i ∉ V) : closedA m A V ∧ ∀ i ∈ F, i ∉ V :=
  ⟨fun i _ hi => h i hi, hF⟩
''')
else:
    L('''/-- hub form: rows of F out, `∀ i ∉ F, cols V ⊆ cols {i} → i ∈ V` -/
theorem closed_rel (V : Finset (Fin 25)) (hF : ∀ i ∈ F, i ∉ V)
    (h : ∀ i : Fin 25, i ∉ F → colsF m V ⊆ colsF m {i} → i ∈ V) :
    closedA m A V ∧ ∀ i ∈ F, i ∉ V := by
  refine ⟨fun i hiA hi => h i ?_ ?_, hF⟩
  · simpa [A, F] using hiA
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq]
    exact hi j hj
''')
L(f'end {ns}\n')
if a.tail:
    L(open(a.tail).read())
open(a.out, 'w').write('\n'.join(out) + '\n')
chk = subprocess.run([sys.executable, '-I', os.path.join(CLO, 'check_hex.py'), a.out])
if chk.returncode != 0:
    sys.exit('mcq_gen.py: FAIL: output has a hex-like run longer than 16 characters')
print(f'wrote {a.out}: {nleaves} leaf theorems, largest {maxleaf} nodes, total {total_nodes} nodes, '
      f'{os.path.getsize(a.out) // 1024} KB', file=sys.stderr)

#!/usr/bin/env python3
"""mc_gen.py: AG25 closure bound for MANY tables (K = 10 .. ~300) in ONE pruned row DFS, cheap header.

Run with python3 -I.  Usage:
  mc_gen.py (--weights W0.json,W1.json,... | --wlist LIST.txt) (--cap N | --caps N0,N1,...) --out OUT.lean
            [--variant plain|rel18|forced:a,b] [--ns NAME] [--limit NODES] [--tail TAIL.lean]
            [--order r0,r1,...] [--cbits C] [--async] [--simonly] [--stats] [--stub] [--bigsim]

Same results as tools/ag25/closure/multi_gen.py (namespace NAME):
  NAME.closure_le : ∀ V, closedA m A V → (∀ i ∈ F, i ∉ V) → ∀ k < NK, load m (T k) V ≤ cap k
  NAME.closure_sum k hk w (hw : ∀ e, w e ≤ T k e.1 e.2.val) V hV hF s (hs : s ⊆ V ×ˢ colsF m V) : ∑ e ∈ s, w e ≤ cap k
  NAME.closure_sum_real, NAME.closed_plain / closed_sub / closed_rel
but T k is DEFINED from packed rows (AG25V.TV PR c NK: table k, row i, column j = low c bits of subfield
j*(NK+1)+k (width c+11) of PR[i]), so the header is 25 guard ANDs instead of 750·K table lookups
(multi_gen's header costs ~4-6 s per table in the kernel).  `T k i j` evaluates by `decide` as usual.
Every cell must be < 2^C (C = --cbits, default: bit length of the largest cell).
The DFS (AG25M.dfsM) is multi_gen's in the kernel-speed form (closure/ClosureF.lean, closure/multi_ClosureF.lean:
primitive Nat ops, child bound tests before the anyZ walk); same decisions, same node counts or fewer kernel steps.
"""
import json, os, sys, argparse, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
CLO = os.path.join(HERE, 'lib')
M = [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344,
     138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032,
     272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
F30 = (1 << 30) - 1
Z = [F30 & ~x for x in M]
MM = [F30 & x for x in M]

ap = argparse.ArgumentParser()
ap.add_argument('--weights')
ap.add_argument('--wlist')
ap.add_argument('--cap', type=int)
ap.add_argument('--caps')
ap.add_argument('--out', required=True)
ap.add_argument('--variant', default='plain')
ap.add_argument('--ns', default='Inst')
ap.add_argument('--limit', type=int, help='max DFS nodes per leaf theorem (default min(20000, 2500000 // K): memory)')
ap.add_argument('--tail')
ap.add_argument('--order')
ap.add_argument('--cbits', type=int)
ap.add_argument('--noasync', action='store_true', help='(default) set_option Elab.async false: leaves checked one at a time')
ap.add_argument('--async', dest='asyncok', action='store_true', help='let Lean check leaves in parallel (more memory)')
ap.add_argument('--simonly', action='store_true')
ap.add_argument('--bigsim', action='store_true', help='exact big-number simulation (slow; cross-check)')
ap.add_argument('--stub', action='store_true', help='leaf theorems by sorry (glue test only)')
ap.add_argument('--stats', action='store_true', help='report live (not yet safe) tables per inner node')
a = ap.parse_args()

if a.wlist:
    files = [l.strip() for l in open(a.wlist) if l.strip()]
else:
    files = a.weights.split(',')
NK = len(files)
Ws = []
for fn in files:
    W = [[0] * 30 for _ in range(25)]
    for key, v in json.load(open(fn)).items():
        i, j = map(int, key.split(','))
        assert 0 <= i < 25 and 0 <= j < 30 and int(v) == v and v >= 0
        W[i][j] = int(v)
    Ws.append(W)
if a.limit is None:
    a.limit = min(20000, 2500000 // NK)
if a.caps:
    caps = [int(x) for x in a.caps.split(',')]
else:
    assert a.cap is not None, '--cap or --caps'
    caps = [a.cap] * NK
assert len(caps) == NK and all(c >= 0 for c in caps)

if a.variant == 'plain':
    Fs = set()
elif a.variant == 'rel18':
    Fs = {18}
elif a.variant.startswith('forced:'):
    Fs = {int(x) for x in a.variant[7:].split(',') if x}
else:
    sys.exit('unknown variant')

mx = max(max(max(r) for r in W) for W in Ws)
cb = a.cbits if a.cbits else max(1, mx.bit_length())
assert mx < (1 << cb), f'largest cell {mx} needs more than --cbits {cb}'
d = cb + 10
w = cb + 11
q = NK + 1
b = w * q
KM = (1 << b) - 1
C = sum(((1 << d) - 1 - min(caps[k], (1 << d) - 1)) << (k * w) for k in range(NK))
H = sum((1 << d) << (k * w) for k in range(NK))
def cellv(i, j): return sum(Ws[k][i][j] << (k * w) for k in range(NK))
def pk(i): return sum(cellv(i, j) << (b * j) for j in range(30))
def ex(mask): return sum(KM << (b * j) for j in range(30) if mask >> j & 1)
def okx(x): return ((x % KM + C) & H) == 0
PRo = [pk(i) for i in range(25)]
# guard check in Python (the kernel re-checks it)
gF = sum((((1 << w) - 1) if k + 1 == q else ((1 << cb) * ((1 << (w - cb)) - 1))) << (w * k) for k in range(q))
G = sum(gF << (b * j) for j in range(30))
assert all(p & G == 0 and p < (1 << (b * 30)) for p in PRo)

rowtot = [sum(sum(W[i]) for W in Ws) for i in range(25)]
if a.order:
    order = [int(x) for x in a.order.split(',')]
    assert sorted(order) == list(range(25))
else:
    order = sorted(range(25), key=lambda i: (i in Fs, -rowtot[i], i))
ents = []
for k, r in enumerate(order):
    fl = 2 if r in Fs else 0
    ents.append(dict(r=r, fl=fl, ez=ex(Z[r]), em=ex(MM[r]), p=PRo[r],
                     R=sum(PRo[i] for i in order[k:])))
E0 = ex(F30)

sys.setrecursionlimit(100000)
def anyZ(c, X): return any(c & x == 0 for x in X)
sizes = {}
STATS = [0, 0, 0, []]
def sim(k, E, S, X, path=''):
    """exact simulation of AG25M.dfsM: (ok, nodes); records the subtree size of every node by path"""
    if k == 25:
        sizes[path] = 1
        return (okx(S & E), 1)
    e = ents[k]
    if okx((S + e['R']) & E):
        sizes[path] = 1
        return (True, 1)
    if a.stats:
        live = ((((S + e['R']) & E) % KM + C) & H).bit_count()
        STATS[0] += 1; STATS[1] += live; STATS[2] = max(STATS[2], live)
        if len(path) <= 6: STATS[3].append((len(path), live))
    n = 1
    if e['fl'] == 2 or anyZ(E & e['ez'], X):
        ok1 = True
    else:
        ok1, n1 = sim(k + 1, E & e['ez'], S + e['p'], X, path + '1'); n += n1
    if not ok1:
        return (False, n)
    if e['fl'] == 0:
        if E & e['em'] == 0:
            ok2 = True
        else:
            ok2, n2 = sim(k + 1, E, S, [e['em']] + X, path + '0'); n += n2
    else:
        ok2, n2 = sim(k + 1, E, S, X, path + '0'); n += n2
    sizes[path] = n
    return (ok2, n)

# fast simulation (numpy, compact column masks): same decisions as the packed test, because no field
# overflows (Good); --bigsim runs the exact big-number simulation instead (slow for K > 100)
import numpy as np
Wn = np.array([[[Ws[k][i][j] for j in range(30)] for k in range(NK)] for i in range(25)], dtype=np.int64)
capn = np.array(caps, dtype=np.int64)
Rn = [Wn[order[k:]].sum(0) for k in range(25)]
IDX = {}
def cidx(c):
    v = IDX.get(c)
    if v is None:
        v = IDX[c] = np.array([j for j in range(30) if c >> j & 1], dtype=np.int64)
    return v
def okn(T, c):
    ix = cidx(c)
    return bool((T[:, ix].sum(1) <= capn).all())
def simn(k, c, S, X, path=''):
    if k == 25:
        sizes[path] = 1
        return (okn(S, c), 1)
    e = ents[k]; r = e['r']
    T = S + Rn[k]
    if okn(T, c):
        sizes[path] = 1
        return (True, 1)
    if a.stats:
        live = int((T[:, cidx(c)].sum(1) > capn).sum())
        STATS[0] += 1; STATS[1] += live; STATS[2] = max(STATS[2], live)
        if len(path) <= 6: STATS[3].append((len(path), live))
    n = 1
    c1 = c & Z[r]
    if e['fl'] == 2 or anyZ(c1, X):
        ok1 = True
    else:
        ok1, n1 = simn(k + 1, c1, S + Wn[r], X, path + '1'); n += n1
    if not ok1:
        return (False, n)
    if e['fl'] == 0:
        if c & MM[r] == 0:
            ok2 = True
        else:
            ok2, n2 = simn(k + 1, c, S, [MM[r]] + X, path + '0'); n += n2
    else:
        ok2, n2 = simn(k + 1, c, S, X, path + '0'); n += n2
    sizes[path] = n
    return (ok2, n)

if a.bigsim:
    ok, total_nodes = sim(0, E0, 0, [])
else:
    ok, total_nodes = simn(0, F30, np.zeros((NK, 30), dtype=np.int64), [])
print(f'NK={NK} cbits={cb} d={d} w={w} b={b} caps={sorted(set(caps))} max cell={mx} order={order}', file=sys.stderr)
print(f'dfsM result {ok}, nodes {total_nodes}', file=sys.stderr)
if a.stats and STATS[0]:
    print(f'live tables per inner node: mean {STATS[1] / STATS[0]:.1f} of {NK}, max {STATS[2]}; '
          f'depth<=6: ' + ', '.join(f'{dd}:{l}' for dd, l in STATS[3][:12]), file=sys.stderr)
if not ok:
    sys.exit('DFS fails: bound not provable for some table (closed V over its cap, or bound too weak)')
if a.simonly:
    sys.exit(0)

out = []
def L(s): out.append(s)
def hx(n):
    """hex literal with '_' every 16 digits (hub screen: no [0-9a-fA-F] run longer than 16)"""
    if n < 10 ** 9:
        return str(n)
    h = format(n, 'x')
    parts = []
    while h:
        parts.append(h[-16:]); h = h[:-16]
    return '0x' + '_'.join(reversed(parts))
L(open(os.path.join(CLO, 'ClosureF.lean')).read().rstrip() + '\n')   # kernel-speed libs (2026-12-19)
L(open(os.path.join(CLO, 'multi_ClosureF.lean')).read().rstrip() + '\n')
L(open(os.path.join(HERE, 'MultiV.lean')).read().rstrip() + '\n')
ns = a.ns
if not a.asyncok:
    L('-- check the leaf theorems one at a time (kernel memory is per theorem; parallel leaves add up)')
    L('set_option Elab.async false\n')
L(f'namespace {ns}\nopen AG25C AG25M AG25V\n')
L(f'def m : List ℕ := {json.dumps(M).replace(" ", "")}')
L('set_option maxRecDepth 100000')
L(f'def c : ℕ := {cb}\ndef NK : ℕ := {NK}\ndef d : ℕ := {d}\ndef b : ℕ := {b}')
for i in range(25):
    L(f'def P{i} : ℕ := {hx(PRo[i])}')
L('def PR : List ℕ := [' + ','.join(f'P{i}' for i in range(25)) + ']')
L('/-- table k: `T k i j` -/\nabbrev T : ℕ → Fin 25 → ℕ → ℕ := TV PR c NK')
L(f'def capL : List ℕ := [{",".join(hx(x) for x in caps)}]')
L('/-- cap of table k -/\ndef cap (k : ℕ) : ℕ := capL.getD k 0')
Fset = '∅' if not Fs else '{' + ', '.join(map(str, sorted(Fs))) + '}'
L(f'def A : Finset (Fin 25) := Finset.univ.filter fun i => i ∉ ({Fset} : Finset (Fin 25))')
L(f'def F : Finset (Fin 25) := {Fset}')
L(f'def KM : ℕ := {hx(KM)}\ndef C : ℕ := {hx(C)}\ndef H : ℕ := {hx(H)}')
L('def G : ℕ := guardR c (c + 11) (NK + 1)')
L(f'def E0 : ℕ := EX b (fun _ => True)')
for k in range(24, -1, -1):
    L(f"def R{k} : ℕ := P{ents[k]['r']}" + (f" + R{k+1}" if k < 24 else ''))
for k, e in enumerate(ents):
    r = e['r']
    L(f"def e{k} : Ent := ⟨{r}, {e['fl']}, EX b (fun j => okN m {r} j), EX b (fun j => ¬ okN m {r} j), P{r}, R{k}⟩")
L('def D25 : List Ent := []')
for k in range(24, -1, -1):
    L(f'def D{k} : List Ent := e{k} :: D{k+1}')
L('abbrev SP : List Ent → ℕ → ℕ → List ℕ → Prop := SoundP m b (TT d NK T) A F (QM m NK cap T)')
L('')
L('theorem hG : Good b d NK KM C H cap T :=\n  good_of PR c NK b d KM C H cap (by decide +kernel) (by decide +kernel) (by decide +kernel)'
  '\n    (by decide +kernel) (by decide +kernel)')
L('theorem hcov : ∀ i : Fin 25, i ∈ D0.map Ent.r := by decide +kernel')
L('theorem hwf : WF m b (TT d NK T) A F D0 :=\n  wf_of m PR c NK b d G A F D0 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)')
L('')

decls = []
nleaves = 0
maxleaf = 0
def build(k, E, S, X, path, Eexp, Sexp, Xexp, n):
    global nleaves, maxleaf
    nm = 'p' + (path or 'root')
    decls.append(f'def E_{nm} : ℕ := {Eexp}\ndef S_{nm} : ℕ := {Sexp}\ndef X_{nm} : List ℕ := {Xexp}')
    typ = f'SP D{k} E_{nm} S_{nm} X_{nm}'
    e = ents[k] if k < 25 else None
    leaf = k == 25 or n <= a.limit or okx((S + e['R']) & E)
    if leaf:
        nleaves += 1; maxleaf = max(maxleaf, n)
        decls.append(f'set_option maxHeartbeats 0 in\n-- {n} nodes\n'
                     f'theorem s_{nm} : {typ} :=\n  ' + ('sorry' if a.stub else 'mainM hG _ _ _ _ (by decide +kernel)'))
        return
    if e['fl'] == 2:
        hin = 'Or.inl rfl'
    elif anyZ(E & e['ez'], X):
        hin = 'Or.inr (Or.inl (by decide +kernel))'
    else:
        n1 = sizes[path + '1']
        build(k + 1, E & e['ez'], S + e['p'], X, path + '1',
              f'E_{nm} &&& e{k}.ez', f'S_{nm} + e{k}.p', f'X_{nm}', n1)
        hin = f'Or.inr (Or.inr s_p{path}1)'
    if e['fl'] == 0 and E & e['em'] == 0:
        hex_ = 'Or.inl ⟨rfl, by decide +kernel⟩'
    else:
        X2 = [e['em']] + X if e['fl'] == 0 else X
        n2 = sizes[path + '0']
        build(k + 1, E, S, X2, path + '0', f'E_{nm}', f'S_{nm}',
              f'cond (Nat.beq e{k}.fl 0) (e{k}.em :: X_{nm}) X_{nm}', n2)
        hex_ = f'Or.inr s_p{path}0'
    decls.append(f'theorem s_{nm} : {typ} :=\n  nodeM hG e{k} D{k+1} E_{nm} S_{nm} X_{nm}\n'
                 f'    ({hin})\n    ({hex_})')

build(0, E0, 0, [], '', 'E0', '0', '[]', total_nodes)
for x in decls:
    L(x)
L('')
L('''/-- the closure bound for all tables at once -/
theorem closure_le : ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) →
    ∀ k < NK, load m (T k) V ≤ cap k :=
  rootM D0 E0 (by decide +kernel) hcov hwf s_proot

theorem closure_sum (k : ℕ) (hk : k < NK) (w : Fin 25 × Fin 30 → ℕ) (hw : ∀ e, w e ≤ T k e.1 e.2.val)
    (V : Finset (Fin 25)) (hV : closedA m A V) (hF : ∀ i ∈ F, i ∉ V)
    (s : Finset (Fin 25 × Fin 30)) (hs : s ⊆ V ×ˢ colsF m V) : ∑ e ∈ s, w e ≤ cap k :=
  le_trans (sum_le_load m (T k) w hw V s hs) (closure_le V hV hF k hk)

theorem closure_sum_real (k : ℕ) (hk : k < NK) (w : Fin 25 × Fin 30 → ℝ) (h0 : ∀ e, 0 ≤ w e)
    (hw : ∀ e, w e ≤ (T k e.1 e.2.val : ℝ))
    (V : Finset (Fin 25)) (hV : closedA m A V) (hF : ∀ i ∈ F, i ∉ V)
    (s : Finset (Fin 25 × Fin 30)) (hs : s ⊆ V ×ˢ colsF m V) : ∑ e ∈ s, w e ≤ (cap k : ℝ) :=
  le_trans (sum_le_load_real m (T k) w h0 hw V s hs) (by exact_mod_cast closure_le V hV hF k hk)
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
    sys.exit('mc_gen.py: FAIL: output has a hex-like run longer than 16 characters')
print(f'wrote {a.out}: {nleaves} leaf theorems, largest {maxleaf} nodes, total {total_nodes} nodes, '
      f'{os.path.getsize(a.out) // 1024} KB', file=sys.stderr)

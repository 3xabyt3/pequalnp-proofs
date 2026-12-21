#!/usr/bin/env python3
"""mcw_gen.py: mc_gen.py with a CELL-COUNT WINDOW: K tables, one pruned row DFS, cheap header, and the caps
proved only for the closed V with  LO ≤ |V \\ {18}| · |cols V| ≤ HI  (AG25W.dfsMW, MultiW.lean).

Run with python3 -I.  Usage:
  mcw_gen.py (--weights W0.json,... | --wlist LIST.txt | --wpack ALL.json) (--cap N | --caps N0,N1,...)
             --window LO..HI --out OUT.lean [--variant plain|rel18|forced:a,b] [--ns NAME] [--limit NODES]
             [--tail TAIL.lean] [--order r0,...] [--cbits C] [--async] [--simonly] [--stats] [--stub]
--wpack: one JSON file holding a list of K tables (each {"i,j": v}).
Results (namespace NAME), with cnt V = (V.erase 18).card (AG25W.cnt):
  NAME.closure_le_w : ∀ V, closedA m A V → (∀ i ∈ F, i ∉ V) → LO ≤ cnt V * (colsF m V).card →
                      cnt V * (colsF m V).card ≤ HI → ∀ k < NK, load m (T k) V ≤ cap k
  NAME.closure_sum_w k hk w hw V hV hF hlo hhi s hs : ∑ e ∈ s, w e ≤ cap k     (s ⊆ V ×ˢ colsF m V, w ≤ T k)
  NAME.closed_plain / closed_sub / closed_rel (as mc_gen)
T k is AG25V.TV PR c NK (packed rows), exactly as mc_gen.  The default mc_gen.py is untouched.
Window soundness: inner nodes prune only by the SWAR weight bound (valid for every V below the node); a full leaf
(V = I) checks the loads only when LO ≤ n·|cols I| ≤ HI (n = |I \\ {18}| carried along), so tables may exceed their
cap on closed sets outside the window.  Kernel cost per node = dfsM's (+ one small add).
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
ap.add_argument('--wpack')
ap.add_argument('--cap', type=int)
ap.add_argument('--caps')
ap.add_argument('--window', required=True, help='LO..HI: cells |V \\ {18}|·|cols V|')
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

LO, HI = (int(x) for x in a.window.split('..'))
assert 0 <= LO <= HI
tabs = []
if a.wpack:
    tabs = json.load(open(a.wpack))
else:
    files = [l.strip() for l in open(a.wlist) if l.strip()] if a.wlist else a.weights.split(',')
    tabs = [json.load(open(fn)) for fn in files]
NK = len(tabs)
Ws = []
for tb in tabs:
    W = [[0] * 30 for _ in range(25)]
    for key, v in tb.items():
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
PRo = [pk(i) for i in range(25)]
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
    ents.append(dict(r=r, fl=fl, ez=ex(Z[r]), em=ex(MM[r]), p=PRo[r], c18=0 if r == 18 else 1,
                     R=sum(PRo[i] for i in order[k:])))
E0 = ex(F30)

sys.setrecursionlimit(100000)
def anyZ(c, X): return any(c & x == 0 for x in X)
sizes = {}
import numpy as np
Wn = np.array([[[Ws[k][i][j] for j in range(30)] for k in range(NK)] for i in range(25)], dtype=np.int64)
capn = np.array(caps, dtype=np.int64)
Rn = [Wn[order[k:]].sum(0) for k in range(25)]
IDX = {}
STATS = [0, 0, 0, 0]   # inner nodes, live sum, max live, full leaves in window
def cidx(c):
    v = IDX.get(c)
    if v is None:
        v = IDX[c] = np.array([j for j in range(30) if c >> j & 1], dtype=np.int64)
    return v
def okn(T, c):
    ix = cidx(c)
    return bool((T[:, ix].sum(1) <= capn).all())
def inwin(n, c):
    v = n * bin(c).count('1')
    return LO <= v <= HI
def simn(k, c, S, X, n, path=''):
    """numpy simulation of AG25W.dfsMW (same decisions: no field overflows, by Good)"""
    if k == 25:
        sizes[path] = 1
        if inwin(n, c):
            STATS[3] += 1
            return (okn(S, c), 1)
        return (True, 1)
    e = ents[k]; r = e['r']
    T = S + Rn[k]
    if okn(T, c):
        sizes[path] = 1
        return (True, 1)
    if a.stats:
        live = int((T[:, cidx(c)].sum(1) > capn).sum())
        STATS[0] += 1; STATS[1] += live; STATS[2] = max(STATS[2], live)
    nn = 1
    c1 = c & Z[r]
    if e['fl'] == 2 or anyZ(c1, X):
        ok1 = True
    else:
        ok1, n1 = simn(k + 1, c1, S + Wn[r], X, n + e['c18'], path + '1'); nn += n1
    if not ok1:
        return (False, nn)
    if e['fl'] == 0:
        if c & MM[r] == 0:
            ok2 = True
        else:
            ok2, n2 = simn(k + 1, c, S, [MM[r]] + X, n, path + '0'); nn += n2
    else:
        ok2, n2 = simn(k + 1, c, S, X, n, path + '0'); nn += n2
    sizes[path] = nn
    return (ok2, nn)

ok, total_nodes = simn(0, F30, np.zeros((NK, 30), dtype=np.int64), [], 0)
print(f'NK={NK} cbits={cb} d={d} w={w} b={b} window={LO}..{HI} caps={min(caps)}..{max(caps)} max cell={mx} '
      f'order={order}', file=sys.stderr)
print(f'dfsMW result {ok}, nodes {total_nodes}, full leaves in window {STATS[3]}', file=sys.stderr)
if a.stats and STATS[0]:
    print(f'live tables per inner node: mean {STATS[1] / STATS[0]:.1f} of {NK}, max {STATS[2]}', file=sys.stderr)
if not ok:
    sys.exit('DFS fails: some closed V in the window is over its cap (or the bound is too weak)')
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
L(open(os.path.join(CLO, 'Closure.lean')).read().rstrip() + '\n')
L(open(os.path.join(CLO, 'multi_Closure.lean')).read().rstrip() + '\n')
L(open(os.path.join(HERE, 'MultiV.lean')).read().rstrip() + '\n')
L(open(os.path.join(HERE, 'MultiW.lean')).read().rstrip() + '\n')
ns = a.ns
if not a.asyncok:
    L('-- check the leaf theorems one at a time (kernel memory is per theorem; parallel leaves add up)')
    L('set_option Elab.async false\n')
L(f'namespace {ns}\nopen AG25C AG25M AG25V AG25W\n')
L(f'def m : List ℕ := {json.dumps(M).replace(" ", "")}')
L('set_option maxRecDepth 100000')
L(f'def c : ℕ := {cb}\ndef NK : ℕ := {NK}\ndef d : ℕ := {d}\ndef b : ℕ := {b}\ndef LO : ℕ := {LO}\ndef HI : ℕ := {HI}')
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
L('abbrev SW : List Ent → ℕ → ℕ → List ℕ → ℕ → Prop := SoundMW m b LO HI (TT d NK T) A F (QM m NK cap T)')
L('')
L('theorem hG : Good b d NK KM C H cap T :=\n  good_of PR c NK b d KM C H cap (by decide +kernel) (by decide +kernel) (by decide +kernel)'
  '\n    (by decide +kernel) (by decide +kernel)')
L('theorem hb30 : 30 < 2 ^ b - 1 := by decide +kernel')
L('theorem hcov : ∀ i : Fin 25, i ∈ D0.map Ent.r := by decide +kernel')
L('theorem hwf : WF m b (TT d NK T) A F D0 :=\n  wf_of m PR c NK b d G A F D0 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)')
L('')

decls = []
nleaves = 0
maxleaf = 0
# the build only needs E/S/X for anyZ / em tests: compact column masks suffice
def build_c(k, c, X, n, path, Eexp, Sexp, Xexp, nn):
    global nleaves, maxleaf
    nm = 'p' + (path or 'root')
    decls.append(f'def E_{nm} : ℕ := {Eexp}\ndef S_{nm} : ℕ := {Sexp}\ndef X_{nm} : List ℕ := {Xexp}')
    typ = f'SW D{k} E_{nm} S_{nm} X_{nm} {n}'
    if k == 25 or nn <= a.limit or sizes[path] == 1:
        nleaves += 1; maxleaf = max(maxleaf, nn)
        decls.append(f'set_option maxHeartbeats 0 in\n-- {nn} nodes\n'
                     f'theorem s_{nm} : {typ} :=\n  ' + ('sorry' if a.stub else 'mainMW hG hb30 _ _ _ _ _ (by decide +kernel)'))
        return
    e = ents[k]; r = e['r']
    c1 = c & Z[r]
    if e['fl'] == 2:
        hin = 'Or.inl rfl'
    elif anyZ(c1, X):
        hin = 'Or.inr (Or.inl (by decide +kernel))'
    else:
        build_c(k + 1, c1, X, n + e['c18'], path + '1',
                f'E_{nm} &&& e{k}.ez', f'S_{nm} + e{k}.p', f'X_{nm}', sizes[path + '1'])
        hin = f'Or.inr (Or.inr s_p{path}1)'
    if e['fl'] == 0 and c & MM[r] == 0:
        hex_ = 'Or.inl ⟨rfl, by decide +kernel⟩'
    else:
        X2 = [MM[r]] + X if e['fl'] == 0 else X
        build_c(k + 1, c, X2, n, path + '0', f'E_{nm}', f'S_{nm}',
                f'cond (Nat.beq e{k}.fl 0) (e{k}.em :: X_{nm}) X_{nm}', sizes[path + '0'])
        hex_ = f'Or.inr s_p{path}0'
    decls.append(f'theorem s_{nm} : {typ} :=\n  nodeMW hG.hpos e{k} D{k+1} E_{nm} S_{nm} X_{nm} {n}\n'
                 f'    ({hin})\n    ({hex_})')

build_c(0, F30, [], 0, '', 'E0', '0', '[]', total_nodes)
for x in decls:
    L(x)
L('')
L('''/-- the window closure bound for all tables at once -/
theorem closure_le_w : ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) →
    LO ≤ cnt V * (colsF m V).card → cnt V * (colsF m V).card ≤ HI →
    ∀ k < NK, load m (T k) V ≤ cap k :=
  rootMW D0 E0 (by decide +kernel) hcov hwf s_proot

theorem closure_sum_w (k : ℕ) (hk : k < NK) (w : Fin 25 × Fin 30 → ℕ) (hw : ∀ e, w e ≤ T k e.1 e.2.val)
    (V : Finset (Fin 25)) (hV : closedA m A V) (hF : ∀ i ∈ F, i ∉ V)
    (hlo : LO ≤ cnt V * (colsF m V).card) (hhi : cnt V * (colsF m V).card ≤ HI)
    (s : Finset (Fin 25 × Fin 30)) (hs : s ⊆ V ×ˢ colsF m V) : ∑ e ∈ s, w e ≤ cap k :=
  le_trans (sum_le_load m (T k) w hw V s hs) (closure_le_w V hV hF hlo hhi k hk)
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
    sys.exit('mcw_gen.py: FAIL: output has a hex-like run longer than 16 characters')
print(f'wrote {a.out}: {nleaves} leaf theorems, largest {maxleaf} nodes, total {total_nodes} nodes, '
      f'{os.path.getsize(a.out) // 1024} KB', file=sys.stderr)

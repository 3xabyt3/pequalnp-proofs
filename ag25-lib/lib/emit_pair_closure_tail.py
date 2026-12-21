#!/usr/bin/env python3
# tool: Lean tail for a 'for all pins p<=q in xs: exists weight table v with Σ v >= N, v <= cap1, support set, closed loads <= CAP' unit: per-pair decide +kernel lemmas n/b/s/cl in namespace NS (tables Q.T k from a multi-closure body) + main theorem rcases glue
# in: --task task.lean (the Main.lean text; its 'theorem ... := by' statement is copied) --xs 6,13,22 (or --pairs 6,6;6,13;...) --a A --l L [--ns W5P --q Q --cap 65000 --total 650130 --bound 7020 --hole 3 --set 0,1,5,6,13,23 --out tail.lean]   out: tail.lean
# by: linux-harvest-D 2026-12-20 (from work/scratch/w5/u28ef/mktail.py, w5/ubb69/mktail.py, w5/u9be2/mktail.py)
import argparse
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--task', default='task.lean'); ap.add_argument('--out', default='tail.lean')
ap.add_argument('--xs', help='pins, e.g. 6,13,22: pairs = all p<=q in this order'); ap.add_argument('--pairs')
ap.add_argument('--a', type=int, required=True); ap.add_argument('--l', type=int, required=True)
ap.add_argument('--ns', default='W5P'); ap.add_argument('--q', default='Q')
ap.add_argument('--cap', type=int, default=65000); ap.add_argument('--total', type=int, default=650130)
ap.add_argument('--bound', type=int, default=7020); ap.add_argument('--hole', type=int, default=3, help='row i != HOLE in the support')
ap.add_argument('--set', default='0,1,5,6,13,23', help='row set H excluded together with its columns')
a = ap.parse_args()
if a.pairs: pairs = [tuple(int(t) for t in s.split(',')) for s in a.pairs.split(';')]
else:
    xs = [int(t) for t in a.xs.split(',')]
    pairs = [(p, q) for i, p in enumerate(xs) for q in xs[i:]]
xs = a.xs and [int(t) for t in a.xs.split(',')] or sorted({x for pq in pairs for x in pq})
Q, NS, CAP, S = a.q, a.ns, a.cap, a.set
stmt = open(a.task).read().split('theorem ', 1)[1].rsplit(':= by', 1)[0]
out = ['', f'namespace {NS}', 'open Finset', '',
f'''theorem cl (k : ℕ) (hk : k < {Q}.NK) (hc : {Q}.cap k ≤ {CAP}) (S : Finset (Fin 25))
    (hS : ∀ i : Fin 25, (∀ j ∈ AG25C.colsF {Q}.m S, ({Q}.m.getD i.val 0).testBit j.val = false) → i ∈ S) :
    (∑ i ∈ S, ∑ j ∈ AG25C.colsF {Q}.m S, {Q}.T k i j.val) ≤ {CAP} := by
  have hcl := {Q}.closed_plain S hS
  have h := {Q}.closure_sum k hk (fun e => {Q}.T k e.1 e.2.val) (fun e => le_refl _) S hcl.1 hcl.2 _
    (Finset.Subset.refl _)
  rw [Finset.sum_product] at h
  exact h.trans hc
''']
for k, (p, q) in enumerate(pairs):
    cond = (f'(({Q}.m.getD i.val 0).testBit ({a.l} : Fin 30).val = false ∨ ¬ ({Q}.m.getD ({a.a} : Fin 25).val 0).testBit j.val = false ∨ '
            f'(i = ({p} : Fin 25) ∧ (({p} : Fin 25) = ({q} : Fin 25) ∨ ¬ ({Q}.m.getD ({q} : Fin 25).val 0).testBit j.val = false)) ∨ '
            f'(i = ({q} : Fin 25) ∧ (({p} : Fin 25) = ({q} : Fin 25) ∨ ¬ ({Q}.m.getD ({p} : Fin 25).val 0).testBit j.val = false)))')
    out.append(f'''set_option maxRecDepth 100000 in
theorem n{k} : {a.total} ≤ ∑ i : Fin 25, ∑ j : Fin 30, {Q}.T {k} i j.val := by decide +kernel

set_option maxRecDepth 100000 in
theorem b{k} : ∀ (i : Fin 25) (j : Fin 30), {Q}.T {k} i j.val ≤ {a.bound} := by decide +kernel

set_option maxRecDepth 100000 in
theorem s{k} : ∀ (i : Fin 25) (j : Fin 30), {Q}.T {k} i j.val ≠ 0 →
    i ≠ {a.hole} ∧ ({Q}.m.getD i.val 0).testBit j.val = false ∧
    ¬ (i ∈ ({{{S}}} : Finset (Fin 25)) ∧ j ∈ (Finset.univ.filter fun j : Fin 30 =>
      ∀ p ∈ ({{{S}}} : Finset (Fin 25)), ({Q}.m.getD p.val 0).testBit j.val = false)) ∧
    {cond} := by decide +kernel
''')
out.append(f'end {NS}\n')
body = ['theorem ' + stmt + ':= by', '  dsimp only', '  intro p hp q hq hpq',
        '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq',
        '  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl']
for x in xs:
    for y in xs:
        if x > y: body.append('  · exact absurd hpq (by decide)')
        else:
            k = pairs.index((x, y))
            body.append(f'  · exact ⟨fun i j => {Q}.T {k} i j.val, {NS}.n{k}, {NS}.b{k}, {NS}.s{k}, fun S hS => {NS}.cl {k} (by decide) (by decide) S hS⟩')
out.append('\n'.join(body) + '\n')
open(a.out, 'w').write('\n'.join(out))
print('wrote', a.out, len(pairs), 'pairs')

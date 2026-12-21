#!/usr/bin/env python3
"""gen_reduce.py SPEC.json OUT.lean [--ns NS] [--min-factor 1.5] [--lib]

Orbit reduction of a ROW-SET case list (cases c : Finset (Fin 25)) under the stabiliser of the
pinned data, written as a Lean section (namespace NS) on top of Sym.lean (--lib pastes Sym.lean in
front so the output compiles alone; otherwise paste Sym.lean yourself once per proof file).

SPEC.json:
  {"cases": [[4,10,11,12], ...],                 # the census (row sets)
   "fixed": [{"row": 4}, {"col": 2}, {"cell": [4,2]}, {"rows": [0,1,5]}, {"cols": [..]},
             {"rect": [0,1,5,6,13,23]},          # cells of R x cols R (setwise)
             {"mask": [N0,...,N24]},              # cell set: bit j of N[i] (setwise)
             {"wmask": [[N0..N24], ...]}]         # weight table as bit planes (each plane setwise)
  }
Output (namespace NS): maps gA_k : Aut MT (each okAut by decide), `Pres a` (the pinned data, as
decidable facts), `pres_gl : ∀ k, Pres (gl k)`, REPS, WIT (case, map index) and
  theorem cases_of_reps (P) (hinv : ∀ a, Pres a → ∀ c, P (actR a c) → P c)
      (hr : ∀ c ∈ REPS, P c) : ∀ w ∈ WIT, P w.1
The worker supplies hinv (statement-specific, from the Sym.lean transport lemmas) and the per-rep
proofs hr (existing certificate generators, one table per REP instead of per case).
Exit 2 if the reduction factor is below --min-factor (nothing written).
"""
import sys, os, json, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ag25sym import *

HERE = os.path.dirname(os.path.abspath(__file__))
MLIT = '[' + ','.join(map(str, M)) + ']'


def L(xs):
    return '[' + ','.join(map(str, xs)) + ']'


def fs(xs):
    return '({' + ', '.join(map(str, sorted(xs))) + '} : Finset (Fin 25))' if xs else '(∅ : Finset (Fin 25))'


def fixed_objs(spec):
    objs, pres = [], []
    for f in spec:
        (k, v), = f.items()
        if k == 'row':
            objs.append(Row(v)); pres.append('a.s %d = %d' % (v, v))
        elif k == 'col':
            objs.append(Col(v)); pres.append('a.t %d = %d' % (v, v))
        elif k == 'cell':
            objs.append(Cell(*v)); pres.append('a.s %d = %d ∧ a.t %d = %d' % (v[0], v[0], v[1], v[1]))
        elif k == 'rows':
            objs.append(Rows(mk(v))); pres.append('actR a %s = %s' % (fs(v), fs(v)))
        elif k == 'cols':
            objs.append(Cols(mk(v)))
            c = '({' + ', '.join(map(str, v)) + '} : Finset (Fin 30))'
            pres.append('actC a %s = %s' % (c, c))
        elif k == 'rect':
            objs.append(rect(mk(v)))
            pres.append('rect MT (actR a %s) = rect MT %s' % (fs(v), fs(v)))
        elif k in ('mask', 'wmask'):
            planes = [v] if k == 'mask' else v
            for N in planes:
                objs.append(Cells(sum(N[i] << (30 * i) for i in range(25))))
                pres.append('(∀ i j, (%s.getD (a.s i).val 0).testBit (a.t j).val = (%s.getD i.val 0).testBit j.val)'
                            % (L(N), L(N)))
        else:
            raise SystemExit('unknown fixed item %r' % f)
    return objs, pres


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec')
    ap.add_argument('out')
    ap.add_argument('--ns', default='RED')
    ap.add_argument('--min-factor', type=float, default=1.5)
    ap.add_argument('--lib', action='store_true')
    a = ap.parse_args()
    spec = json.load(open(a.spec))
    cases = [Rows(mk(c)) for c in spec['cases']]
    objs, pres = fixed_objs(spec.get('fixed', []))
    H = stabiliser(objs)
    reps, assign = orbit_reduce(cases, H)
    fac = len(cases) / len(reps)
    print('cases %d  stabiliser %d  orbits %d  factor %.2f' % (len(cases), len(H), len(reps), fac))
    if fac < a.min_factor:
        print('reduction below --min-factor: nothing written')
        sys.exit(2)
    maps, idx = [], {}
    wit = []
    for k, (r, g) in enumerate(assign):
        if g.key() not in idx:
            idx[g.key()] = len(maps)
            maps.append(g)
        wit.append((spec['cases'][k], idx[g.key()]))
    o = []
    if a.lib:
        o.append(open(os.path.join(HERE, 'Sym.lean')).read())
        o.append('\ndef AG25Sym.MT : List ℕ := %s\n' % MLIT)
    o.append('\nnamespace AG25Sym.%s\nopen AG25Sym\n\n' % a.ns)
    for n, g in enumerate(maps):
        o.append('def gA%d : Aut MT := Aut.ofLists MT %s %s %s %s (by decide +kernel)\n'
                 % (n, L(g.s), L(g.si), L(g.t), L(g.ti)))
    o.append('\ndef MAPS : List (Aut MT) := [%s]\n' % ', '.join('gA%d' % n for n in range(len(maps))))
    o.append('def gl (k : ℕ) : Aut MT := MAPS.getD k (Aut.id MT)\n\n')
    o.append('/-- the pinned data a map must preserve -/\nabbrev Pres (a : Aut MT) : Prop := %s\n\n'
             % (' ∧ '.join('(%s)' % p for p in pres) if pres else 'True'))
    o.append('theorem pres_fin : ∀ k : Fin %d, Pres (gl k) := by decide +kernel\n\n' % len(maps))
    o.append(PRES_ALL.replace('NMAPS', str(len(maps))))
    o.append('def REPS : List (Finset (Fin 25)) := [%s]\n\n' % ', '.join(fs(spec['cases'][r]) for r in reps))
    o.append('def WIT : List (Finset (Fin 25) × ℕ) := [%s]\n\n'
             % ', '.join('(%s, %d)' % (fs(c), k) for c, k in wit))
    o.append(TAIL.replace('NMAPS', str(len(maps))))
    o.append('\nend AG25Sym.%s\n' % a.ns)
    open(a.out, 'w').write(''.join(o))
    print('maps %d, wrote %s' % (len(maps), a.out))


PRES_ALL = r'''theorem actR_id (c : Finset (Fin 25)) : actR (Aut.id MT) c = c := by
  simp [actR, Aut.id]

theorem gl_out (k : ℕ) (hk : NMAPS ≤ k) : gl k = Aut.id MT := by
  have : MAPS.length ≤ k := by simp only [MAPS, List.length_cons, List.length_nil]; omega
  unfold gl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl

'''

TAIL = r'''theorem cases_of_reps (P : Finset (Fin 25) → Prop)
    (hinv : ∀ a : Aut MT, Pres a → ∀ c, P (actR a c) → P c)
    (hr : ∀ c ∈ REPS, P c) : ∀ w ∈ WIT, P w.1 := by
  refine reduce P (fun k c => actR (gl k) c) ?_ WIT REPS (by decide +kernel) hr
  intro k c h
  by_cases hk : k < NMAPS
  · exact hinv _ (pres_fin ⟨k, hk⟩) c h
  · rw [gl_out k (by omega), actR_id] at h; exact h
'''

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
# tool: rank-1 / head-rank hypothesis cut of a statement: children = statement with H (or ¬H, plus a head guard G) inserted before an anchor; by_cases glue with the unit's binder names and hypotheses
# in: --pack pack.json --rules split-rules.txt (theorem name 'OG.Split.S<name>') --anchor TEXT (occurs once, contains ' ∃ (i j : I)') --names 'intro list' --args 'exact args' --mode rank|headrank [--out DIR] [--hyp H --guard G --ins-before ' ∃ (i j : I)']   out: Split.lean, Children.lean, split.json; prints child length growth
# by: linux-harvest-D 2026-12-20 (from work/scratch/w2/rankcut/mk.py, work/scratch/w5/rankcut/mk.py)
import argparse, json, os
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--pack', required=True); ap.add_argument('--rules', required=True)
ap.add_argument('--anchor', required=True); ap.add_argument('--names', required=True); ap.add_argument('--args', required=True)
ap.add_argument('--mode', choices=['rank', 'headrank'], default='rank'); ap.add_argument('--out', required=True)
ap.add_argument('--hyp', default="(∀ (s s' : V) (t t' : W), C i s (Q t) * C i s' (Q t') = C i s (Q t') * C i s' (Q t))")
ap.add_argument('--guard', default='((S w).head? ≠ some i)')
ap.add_argument('--ins-before', default=' ∃ (i j : I)')
a = ap.parse_args()
p = json.load(open(a.pack)); s = p['write']['statement']; s = s if isinstance(s, str) else s['text']
thm = [l for l in open(a.rules) if 'OG.Split.S' in l][0].split('OG.Split.S')[1].split()[0]
assert s.count(a.anchor) == 1, s.count(a.anchor)
H, G, names, args = a.hyp, a.guard, a.names, a.args
def ins(extra): return s.replace(a.anchor, a.anchor.replace(a.ins_before, ' ' + extra + a.ins_before))
if a.mode == 'rank':
    ch = [ins(H + ' →'), ins('¬ ' + H + ' →')]
    proof = f'''  intro h1 h2
  intro {names}
  by_cases hr : {H}
  · exact h1 {args} hr
  · exact h2 {args} hr
'''
else:
    ch = [ins(G + ' → ' + H + ' →'), ins(G + ' → ¬ ' + H + ' →'), ins('¬ ' + G + ' →')]
    proof = f'''  intro h1 h2 h3
  intro {names}
  by_cases hh : {G}
  · by_cases hr : {H}
    · exact h1 {args} hh hr
    · exact h2 {args} hh hr
  · exact h3 {args} hh
'''
lean = 'import Mathlib\n\ntheorem OG.Split.S' + thm + ' : ' + ' → '.join('(' + c + ')' for c in ch) + ' → (' + s + ') := by\n' + proof
os.makedirs(a.out, exist_ok=True)
open(a.out + '/Split.lean', 'w').write(lean)
open(a.out + '/Children.lean', 'w').write('import Mathlib\n\n' + '\n\n'.join('example : Prop := (' + c + ')' for c in ch) + '\n')
json.dump({'og_split': 1, 'children': ch, 'lean': lean}, open(a.out + '/split.json', 'w'), ensure_ascii=False)
print(len(s), [len(c) - len(s) for c in ch])

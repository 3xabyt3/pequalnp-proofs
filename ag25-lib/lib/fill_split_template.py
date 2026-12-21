#!/usr/bin/env python3
# tool: fill the <child N> placeholders of a task's split.json template with child statements and the '  sorry' with a glue proof; optional Lean prelude before the theorem
# in: --template split.json --child FILE (repeat, one per <child N>) --proof glue_proof.lean [--pre glue_pre.lean] --out DIR   out: DIR/Split.lean, DIR/split.json; prints child lengths
# by: linux-harvest-D 2026-12-20 (from work/scratch/w2/l62/mk_split.py, w2/l62/mkchild.py)
import argparse, json, os, re
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--template', required=True); ap.add_argument('--child', action='append', required=True)
ap.add_argument('--proof', required=True); ap.add_argument('--pre'); ap.add_argument('--out', required=True)
a = ap.parse_args()
tmpl = json.load(open(a.template))['lean']
kids = [open(f).read() for f in a.child]
assert len(re.findall(r'<child \d+>', tmpl)) == len(kids), 'child count differs from template placeholders'
thm = tmpl.replace('import Mathlib\n', '')
for i, k in enumerate(kids): thm = thm.replace(f'<child {i+1}>', k)
assert thm.count('  sorry') == 1
thm = thm.replace('  sorry', open(a.proof).read().rstrip('\n'))
pre = open(a.pre).read() if a.pre else ''
lean = 'import Mathlib\n\n' + (pre + '\n' if a.pre else '') + thm.lstrip('\n')
os.makedirs(a.out, exist_ok=True)
open(a.out + '/Split.lean', 'w').write(lean)
json.dump({'og_split': 1, 'children': kids, 'lean': lean}, open(a.out + '/split.json', 'w'), ensure_ascii=False)
print('child lengths', [len(k) for k in kids])

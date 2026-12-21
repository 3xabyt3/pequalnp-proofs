#!/usr/bin/env python3
# tool: 2-child (or k-child) guard split: copy a statement, add a guard conjunct + tighten a bound per child, write Split.lean glue (by_cases + rintro/exact), Children.lean, split.json
# in: --template split.json (task's, has <child N>) | --pack pack.json; --spec spec.json; --out dir   out: Split.lean, Children.lean (or Kids.lean), split.json; prints child lengths; exit 2 on a missing/ambiguous edit
# by: linux-harvest-D 2026-12-20 (from work/scratch/w3/mkopp.py, mk321f.py, mk14e4.py, w2/build99.py)
"""Spec JSON (all strings verbatim Lean text):
  common_edits : [[old, new], ...]       applied to EVERY child after its own edits; old may be {"re": "<regex>"}
                                          (first match in the ORIGINAL statement); '@OLD@' in new = the matched old text; each old must occur exactly once
  child_edits  : [ [[old,new],...], ...] one list per child (the guard goes in here, e.g. new = guard + old)
  glue_body    : text after ":= by\\n" of the Split theorem (the intro/rintro/by_cases/exact lines, end with newline)
  children_file: "examples" (head + `example : Prop := (kid)` lines, Children.lean; default)
                 | "defs" (`import Mathlib` + `def K1 : Prop := (kid)`, Kids.lean)
  Statement source: --template: the text after '(<child N>) → (' (N = number of <child> placeholders) up to ') := by';
                    --pack: pack['write']['statement'] (head 'import Mathlib\\n\\n', theorem name 'OG.Split.'+last part).
  Split = head + 'theorem NAME : (k1) → (k2) → ... → (STMT) := by\\n' + glue_body."""
import json, re, sys, os, argparse

ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('--template'); ap.add_argument('--pack'); ap.add_argument('--spec', required=True)
ap.add_argument('--out', required=True)
a = ap.parse_args()
sp = json.load(open(a.spec))
if a.template:
    lean = json.load(open(a.template))['lean']
    head, rest = lean.split('theorem ', 1)
    name = rest.split(' :', 1)[0]
    n = len(re.findall(r'<child \d+>', lean))
    mk = f'(<child {n}>) → ('
    stmt = rest.split(mk, 1)[1].rsplit(') := by', 1)[0]
else:
    p = json.load(open(a.pack))['write']
    st = p['statement']; stmt = (st['text'] if isinstance(st, dict) else st).strip()
    head = 'import Mathlib\n\n'; name = 'OG.Split.' + p['theorem'].split('.')[-1]
def res(o):
    if isinstance(o, dict):
        m = re.search(o['re'], stmt); o = m.group(0)
    return o
kids = []
for ce in sp['child_edits']:
    s = stmt
    for old, new in ce + sp.get('common_edits', []):
        old = res(old)
        if s.count(old) != 1: print('EDIT-NOT-UNIQUE', s.count(old), repr(old[:80])); sys.exit(2)
        s = s.replace(old, new.replace('@OLD@', old))
    kids.append(s)
glue = head + 'theorem ' + name + ' : ' + ' → '.join('(' + k + ')' for k in kids) + ' → (' + stmt + ') := by\n' + sp['glue_body']
os.makedirs(a.out, exist_ok=True)
open(a.out + '/Split.lean', 'w').write(glue)
if sp.get('children_file', 'examples') == 'defs':
    open(a.out + '/Kids.lean', 'w').write('import Mathlib\n\n' + '\n\n'.join(f'def K{i+1} : Prop := ({k})' for i, k in enumerate(kids)) + '\n')
else:
    open(a.out + '/Children.lean', 'w').write(head + ''.join(f'example : Prop := ({k})\n' for k in kids))
json.dump({'og_split': 1, 'children': kids, 'lean': glue}, open(a.out + '/split.json', 'w'), ensure_ascii=False)
print([len(k) for k in kids])

#!/usr/bin/env python3
# tool: parse a task's Main.lean/Main.lean.orig: theorem name, statement text, the 25 row masks, every integer list (with its preceding context), big numeric literals, Nat.ofDigits lists
# in: FILE [--field name|stmt|masks|lists|bigs|ofdigits|sorry] [--min-digits 20] [--min-list 3]   out: JSON on stdout (all fields) or the one field (stmt = raw text; others JSON); exit 1 if no theorem
# by: linux-harvest-D 2026-12-20 (from work/scratch/w2/cx/cx_parse.py read_main, w2/p3946/chk.py, w2/p53f1/dec.py, w5/closure/inst891.py)
"""Fields:
  name      theorem identifier after 'theorem '
  stmt      text between 'theorem NAME :' and the LAST ':= by' (stripped)
  masks     first integer list of length 25 with all entries < 2^30 (AG25 zero-table rows: bit j set = cell not ok), else null
  lists     [{"ctx": 30 chars before '[', "vals": [ints]}] for every [n,n,..] with >= --min-list entries (ints, '_' allowed)
  bigs      [{"digits": n, "value": "decimal string", "ctx": ...}] for every integer literal with >= --min-digits digits
  ofdigits  [{"base": "10^8", "vals": [..]}] for every `Nat.ofDigits (BASE) [..]`
  sorry     true if the body is still `sorry`"""
import argparse, json, re, sys
ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
ap.add_argument('file'); ap.add_argument('--field'); ap.add_argument('--min-digits', type=int, default=20)
ap.add_argument('--min-list', type=int, default=3)
a = ap.parse_args()
t = open(a.file).read()
m = re.search(r'theorem\s+(\S+)\s*:\s*', t)
if not m: print('no theorem', file=sys.stderr); sys.exit(1)
rest = t[m.end():]; k = rest.rfind(':= by')
stmt = (rest[:k] if k >= 0 else rest).rstrip()
lists = []
for mm in re.finditer(r'\[\s*(-?[0-9_]+(?:\s*,\s*-?[0-9_]+)+)\s*\]', t):
    vals = [int(x.replace('_', '')) for x in mm.group(1).split(',')]
    if len(vals) >= a.min_list: lists.append({'ctx': t[max(0, mm.start() - 30):mm.start()], 'vals': vals})
masks = next((l['vals'] for l in lists if len(l['vals']) == 25 and all(0 <= v < 2 ** 30 for v in l['vals'])), None)
bigs = [{'digits': len(g), 'value': g.replace('_', ''), 'ctx': t[max(0, mm.start() - 30):mm.start()]}
        for mm in re.finditer(r'(?<![0-9A-Za-z_.])([0-9][0-9_]*)(?![0-9A-Za-z_.])', t)
        for g in [mm.group(1).replace('_', '')] if len(g) >= a.min_digits]
od = [{'base': mm.group(1), 'vals': [int(x) for x in mm.group(2).split(',')]}
      for mm in re.finditer(r'Nat\.ofDigits\s*\(([^)]*)\)\s*\[([0-9,\s]+)\]', t)]
out = {'name': m.group(1), 'stmt': stmt, 'masks': masks, 'lists': lists, 'bigs': bigs, 'ofdigits': od,
       'sorry': t.rstrip().endswith('sorry')}
if a.field:
    v = out[a.field]; print(v if a.field == 'stmt' or a.field == 'name' else json.dumps(v, ensure_ascii=False))
else: json.dump(out, sys.stdout, ensure_ascii=False)

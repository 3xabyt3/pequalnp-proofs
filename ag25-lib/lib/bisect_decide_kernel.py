#!/usr/bin/env python3
# tool: find which `by decide +kernel` lemma of a generated Lean proof is slow/heavy: write one file per target lemma with every OTHER kernel decision replaced by sorry (optionally compile + time each)
# in: --file proof.lean --targets name1 name2 .. [--a-start 'namespace PK' --b-start 'namespace PG' --a-sorry 'OLD=>NEW' (repeat) --marker 'by decide +kernel' --decl lemma --out-dir D --prefix b_ --compile 'lean_compile.sh']   out: D/b_<target>.lean; lists the lemma names found; with --compile prints rc, wall seconds, first error lines per target
# by: linux-harvest-D 2026-12-20 (from work/scratch/w5/u2ed8/t/bisect.py)
import argparse, os, subprocess, sys, time
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--file', required=True); ap.add_argument('--targets', nargs='*', default=[])
ap.add_argument('--a-start', default='namespace PK', help='start of the block whose kernel decisions are all sorried')
ap.add_argument('--b-start', default='namespace PG', help='start of the block scanned for lemmas (rest of file)')
ap.add_argument('--a-sorry', action='append', default=[':= by decide +kernel=>:= sorry'], help="'OLD=>NEW' replacements inside block A")
ap.add_argument('--marker', default='by decide +kernel'); ap.add_argument('--decl', default='lemma')
ap.add_argument('--out-dir', default='.'); ap.add_argument('--prefix', default='b_'); ap.add_argument('--compile')
a = ap.parse_args()
s = open(a.file).read()
i = s.index(a.a_start); j = s.index(a.b_start)
pk = s[i:j]
for r in a.a_sorry:
    o, n = r.split('=>', 1); pk = pk.replace(o, n)
g = s[j:]
parts = g.split(a.marker)
names = []
for k in range(1, len(parts)):
    prev = ''.join(parts[:k])[-600:]; names.append(prev[prev.rfind(a.decl):].split()[1])
print(names, flush=True)
os.makedirs(a.out_dir, exist_ok=True)
for target in a.targets:
    out = parts[0]
    for k, p in enumerate(parts[1:]):
        out += (a.marker if names[k] == target else 'sorry') + p
    fn = f'{a.out_dir}/{a.prefix}{target.replace(chr(39), "q")}.lean'
    open(fn, 'w').write(s[:i] + pk + out)
    if a.compile:
        t0 = time.time()
        r = subprocess.run(a.compile.split() + [fn], capture_output=True, text=True)
        errs = [l for l in (r.stdout + r.stderr).splitlines() if 'error' in l or 'Terminated' in l]
        print(target, 'rc', r.returncode, 'wall %.0f' % (time.time() - t0), errs[:3], flush=True)
    else: print('wrote', fn)

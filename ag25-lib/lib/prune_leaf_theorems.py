#!/usr/bin/env python3
# tool: from a generated closure-shape Lean file keep only ONE leaf theorem (s_<name>) and drop the other leaves, the node theorems, the final closure_shape/T_eq theorems and #print axioms (to time or debug one leaf alone)
# in: SRC.lean DST.lean KEEP   (KEEP = leaf theorem name, e.g. s_12; leaves are `set_option maxHeartbeats 0 in` + blank-free line + `theorem s_...`)   out: DST.lean
# by: linux-harvest-D 2026-12-20 (from work/scratch/w6/s10ec/shape/cut1.py)
import sys
if len(sys.argv) != 4:
    print('usage: prune_leaf_theorems.py SRC.lean DST.lean KEEP   (see the # tool: header)'); sys.exit(0 if sys.argv[1:2] in (['-h'], ['--help']) else 2)
src, dst, keep = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(src).read()
lines = s.split('\n')
res = []; i = 0
while i < len(lines):
    l = lines[i]
    if l.startswith('set_option maxHeartbeats 0 in') and i + 2 < len(lines) and lines[i+2].startswith('theorem s_'):
        name = lines[i+2].split()[1]
        if name != keep:
            i += 4; continue
    if l.startswith('theorem s_') and lines[i+1].startswith('  nodeS'):
        i += 4; continue
    if l.startswith('/-- the closure bound') or l.startswith('/-- all tables') or l.startswith('theorem closure_shape') or l.startswith('theorem T_eq'):
        while i < len(lines) and lines[i].strip() != '': i += 1
        continue
    if l.startswith('#print axioms'):
        i += 1; continue
    res.append(l); i += 1
open(dst, 'w').write('\n'.join(res) + '\n')

#!/usr/bin/env python3
# tool: 220-line attack-line unit (2x3 readers, bilinear C : Fin 3 -> Fin 2 -> Fin 3 -> Z, tens digit of the layout <= 2): whole-file proof = the unit's Main.lean with `sorry` replaced by the body of a solved template file
# in: gen220.py <Main.lean(.orig)> <out.lean> [template.lean=f1b989b57951.lean]   out: out.lean; exit 2 NOT-THIS-VARIANT, 3 NO-ROUTE (tens digit > 2)
# by: linux-harvest-D 2026-12-20 (from work/scratch/w3/gen220.py)
import sys, re
if len(sys.argv) < 3: print("usage: emit_attack_line_220.py Main.lean out.lean [template.lean] (see the # tool: header)"); sys.exit(2)
src=open(sys.argv[1]).read()
if 'w.reverse' in src or 'run 3 B y w j' not in src or 'Fin 3 → Fin 2 → Fin 3 → ℤ' not in src:
  print('NOT-THIS-VARIANT'); sys.exit(2)
k=int(re.search(r"getD \(\(37 \* (\d+) \+ 63\) % 220\) 0",src).group(1))
Lz=[i for i in range(1000) if i%10<= i//10%10 <= i//100]; z=Lz[(37*k+63)%220]
d=[(z//10**c)%10 for c in range(3)]
print('layout',k,'z',z,'digits',d)
if d[1]>2: print('NO-ROUTE (tens digit > 2)'); sys.exit(3)
tpl=open(sys.argv[3] if len(sys.argv)>3 else 'f1b989b57951.lean').read()
pre=tpl[:tpl.index('theorem OG.')]; body=tpl[tpl.index('  intro V M L z d tab fit run'):]
assert src.count('  sorry')==1
open(sys.argv[2],'w').write(pre+src.replace('import Mathlib\n\n','',1).replace('  sorry\n',body if body.endswith('\n') else body+'\n'))
print('WROTE',sys.argv[2])

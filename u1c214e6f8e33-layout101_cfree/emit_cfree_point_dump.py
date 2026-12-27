# w5 1c21: write a cf_*.json point as an lr-style dump (side markers, letter matrices, x y) for check_layout101_sideform_hyps.py
import sys, json, numpy as np
sys.path.insert(0, '.')
from search_layout101_cfree_letters import letters
v = np.array(json.load(open(sys.argv[1]))['vec'], dtype=np.int64)
nm = {None: 'blank', 0: 'red', 1: 'blue', 2: 'green'}
for s, off, p in (('A', 0, [1, 1, 0]), ('B', 36, [0, 0, 1])):
    print(f'side {s}: (cf point)')
    M = letters(v, off, p)
    for (c, b), X in M.items():
        print(f"  {s}({nm[c]},{'T' if b else 'F'}) = [" + ','.join('[' + ','.join(str(int(t)) for t in r) + ']' for r in X) + ']')
print('x=[' + ','.join(str(int(t)) for t in v[72:75]) + '] y=[' + ','.join(str(int(t)) for t in v[75:78]) + ']')

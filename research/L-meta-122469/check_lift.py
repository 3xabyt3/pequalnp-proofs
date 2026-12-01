# Check the 11-gate AND/OR circuit for G-3 and its 12-gate lift to G (L-meta-122469).
from itertools import product
G  = [(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(2,6),(3,6),(4,6),(5,6),(0,7),(2,7),(3,7),(4,7),(5,7),(6,7)]
G3 = [e for e in G if 3 not in e]
# gates in original vertex labels; 'gK' refers to gate K
C = [('g7','OR','x0','x1'),('g8','OR','x6','x7'),('g9','AND','x6','x7'),('g10','OR','g7','g8'),
     ('g11','OR','x5','g8'),('g12','OR','x4','x5'),('g13','OR','x0','x2'),('g14','AND','g11','g13'),
     ('g15','OR','g9','g14'),('g16','AND','g10','g12'),('g17','OR','g15','g16')]
def run(x, lift):
    v = {f'x{i}': x[i] for i in range(8)}
    if lift: v['x2'] = x[2] | x[3]          # prepended OR(x2,x3)
    for n,op,a,b in C: v[n] = (v[a] & v[b]) if op=='AND' else (v[a] | v[b])
    return v['g17']
edge = lambda E,x: int(any(x[a] and x[b] for a,b in E))
ok3 = all(run(x,False)==edge(G3,x) for x in product((0,1),repeat=8) if x[3]==0)
okG = all(run(x,True)==edge(G,x) for x in product((0,1),repeat=8))
print('G-3 (128 inputs):', ok3, '| G via OR(x2,x3) (256 inputs):', okG)

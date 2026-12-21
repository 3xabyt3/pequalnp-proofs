#!/usr/bin/env python3
# tool: append to a rect-cover CNF (encode_rect_cover_cnf.py map) the ordering key S c7 <= key S c9 <= ... where key c = S c + 2^nrows*cls(c), cls(c) = first matching rule "cell (i,j) is hit by c" (hit = row i in S c and S c avoids every 1 of column j in M) -> class value, else default class; exact (avoid vars with both directions), lex comparator MSB first; optional extra unit/raw clauses on hit literals
# in: CNF MAP OUT --chain 7,9,10,8 --rule 14:0=0 --rule 10:12=2 --default 1 [--cube "hit:c:i:j" | "-hit:c:i:j" ...]   out: OUT.cnf (header fixed), prints vars/clauses
# by: w6 2026-12-20 (from 09f554acf82a: 'key S 7 <= key S 9 <= key S 10 <= key S 8' symmetry hyps of AG(2,5) colouring pieces)
import sys, json, argparse

ap = argparse.ArgumentParser()
ap.add_argument('cnf'); ap.add_argument('map'); ap.add_argument('out')
ap.add_argument('--chain', required=True)
ap.add_argument('--rule', action='append', default=[], help='i:j=v (class v if cell (i,j) hit), first match wins')
ap.add_argument('--default', type=int, default=1)
ap.add_argument('--cube', action='append', default=[], help='unit literal hit:c:i:j or -hit:c:i:j (repeatable)')
a = ap.parse_args()

lines = open(a.cnf).read().split('\n')
hdr = [l for l in lines if l.startswith('p cnf')][0].split()
nv, nc = int(hdr[2]), int(hdr[3])
body = [l for l in lines if l and not l.startswith('p ') and not l.startswith('c ')]
mp = json.load(open(a.map))
M = mp['M']; ncols = mp.get('ncols', 30); nrows = len(M)
X = lambda k, i: mp['x'][f'{k},{i}']
cl = []
def new():
    global nv
    nv += 1
    return nv
avc = {}
def av(c, j):
    if (c, j) not in avc:
        v = new(); ones = [i for i in range(nrows) if M[i] >> j & 1]
        for i in ones: cl.append([-v, -X(c, i)])
        cl.append([v] + [X(c, i) for i in ones])
        avc[(c, j)] = v
    return avc[(c, j)]
hc = {}
def hit(c, i, j):
    if (c, i, j) not in hc:
        v = new(); x = X(c, i); w = av(c, j)
        cl.extend([[-v, x], [-v, w], [v, -x, -w]])
        hc[(c, i, j)] = v
    return hc[(c, i, j)]

rules = [(int(r.split('=')[0].split(':')[0]), int(r.split('=')[0].split(':')[1]), int(r.split('=')[1])) for r in a.rule]
vals = sorted(set([v for _, _, v in rules] + [a.default]))
nb = max(1, max(vals).bit_length())

def keybits(c):
    # class value bits (MSB first) as literals via one-hot class selectors, then S bits MSB first
    sel = []  # (selector var, value)
    prev = []  # hit vars of earlier rules (must be false)
    for (i, j, v) in rules:
        h = hit(c, i, j); s = new()
        # s <-> h & all prev false
        cl.append([-s, h]); [cl.append([-s, -p]) for p in prev]
        cl.append([s, -h] + prev)
        sel.append((s, v)); prev = prev + [h]
    s = new(); [cl.append([-s, -p]) for p in prev]; cl.append([s] + prev); sel.append((s, a.default))
    bits = []
    for b in reversed(range(nb)):
        t = new(); on = [s for s, v in sel if v >> b & 1]
        # t <-> OR(on)
        for s in on: cl.append([t, -s])
        cl.append([-t] + on)
        bits.append(t)
    return bits + [X(c, i) for i in reversed(range(nrows))]

def leq(A, B):
    e = new(); cl.append([e])
    for k in range(len(A)):
        x, y = A[k], B[k]
        cl.append([-e, -x, y])
        if k + 1 < len(A):
            e2 = new()
            cl.append([-e, -x, -y, e2]); cl.append([-e, x, y, e2])
            e = e2

chain = [int(t) for t in a.chain.split(',')]
keys = [keybits(c) for c in chain]
for p, q in zip(keys, keys[1:]): leq(p, q)
for t in a.cube:
    neg = t.startswith('-'); _, c, i, j = t.lstrip('-').split(':')
    h = hit(int(c), int(i), int(j)); cl.append([-h if neg else h])
with open(a.out, 'w') as f:
    f.write(f'p cnf {nv} {nc + len(cl)}\n')
    for l in body: f.write(l + '\n')
    for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
print('vars', nv, 'clauses', nc + len(cl), 'added', len(cl))

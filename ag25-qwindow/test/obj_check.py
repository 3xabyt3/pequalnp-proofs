#!/usr/bin/env python3
"""obj_check.py K_IDS...: cell-only objective of the s128f test tables: sum_{x in e} p_x vs 10*M (e = d \\ B t)."""
import sys, os, json, pickle
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lib')); import ag25 as g
S128 = os.environ.get('S128', 's128f')
HERE = os.path.dirname(os.path.abspath(__file__))
S, cases = pickle.load(open(os.path.join(S128, 'cases.pkl'), 'rb'))
BL = g.blocks(); free = [bl for bl in BL if not bl[0] >> 1 & 1]
def B(P, L): return {(i, j) for i in g.bits(P) if i != 1 for j in g.bits(L)}
for k in sys.argv[1:]:
    p = {tuple(map(int, key.split(','))): v for key, v in json.load(open(os.path.join(HERE, 'data', f'p_{k}.json'))).items()}
    t = free[cases[int(k)][1]]
    q = json.load(open(os.path.join(HERE, 'data', 'q.json')))
    d = {tuple(map(int, key.split(','))) for key in q}
    e = d - B(*t)
    obj = sum(p.get(c, 0) for c in e)
    print(f'k={k} t rows {g.bits(t[0])}: sum_e p = {obj}, 10*M = 100000, ratio {obj / 10000:.4f}')

# driver (w5 dc1619b1d6d7): EXACT-AREA COVER CNF (enc5 = enc4 + cover by 12 slots: H, 9 K, 2 free R; env NOG=1 drops |G| counter). slot 0 = H (3 rows, pin (2,18)); slots 1..9 = the 9 closed K boxes;
# per K slot: full-equivalence unary row / column counters o[t] <-> #rows >= t, p[t] <-> #cols >= t; shape indicators
# S(r,c) <-> rows = r and cols = c over the closed shapes of area >= 34 (exactly one per slot); area bits A[th] <-> area >= th
# (th = 35..54); hyps: >= 5 slots of area >= 48 (slots 1..5 WLOG), sum (area - 34) <= 460 - 306 = 154, sum != 450 not used,
# |G| <= 2 min area: U[t] <-> #target cells outside H and the K boxes >= t, and U[2th+1] -> A_k[th+1] for every k, th.
import sys, json
sys.path.insert(0, '.')
import encode_rect_cover_cnf as E
out = sys.argv[1]
SHAPES = [(2,19),(3,14),(3,15),(4,9),(4,11),(4,12),(5,7),(5,8),(5,9),(5,10),(6,6),(6,7),(6,8),(6,9),(7,5),(7,6),(7,7),
          (8,5),(8,6),(9,4),(9,5),(10,4),(10,5),(11,4),(12,3),(13,3)]
sp = {"K": 12, "style": "closed", "nonempty": True, "cover": True,
      "skip": [{"rows": [0,1,5,6,13,23], "cols": "closure"}, {"rows": [1,6,15,19], "cols": "closure"}],
      "clauses": [["x:0:2"], ["y:0:18"]],
      "atmost": [{"lits": ["x:0:*"], "k": 3}], "atleast": [{"lits": ["x:0:*"], "k": 3}]}
e = E.Enc(sp)
e.build()
cl = e.cl
def counter(xs, T):
    """full-equivalence sequential counter: returns o[1..T], o[t] <-> sum(xs) >= t"""
    prev = [None] * (T + 1)          # prev[t] for prefix i-1; None = false (t >= 1); t = 0 is true
    for i, xv in enumerate(xs):
        cur = [None] * (T + 1)
        for t in range(1, min(i + 1, T) + 1):
            v = e.new(); cur[t] = v
            a = prev[t]                       # s[i-1][t]
            b = prev[t - 1] if t > 1 else True  # s[i-1][t-1]
            # v <-> a or (x and b)
            if a is not None:
                cl.append([-a, v])
            if b is True:
                cl.append([-xv, v])
                cl.append([-v, xv] + ([a] if a is not None else []))
            elif b is not None:
                cl.append([-xv, -b, v])
                cl.append([-v, xv] + ([a] if a is not None else []))
                cl.append([-v, b] + ([a] if a is not None else []))
            else:
                cl.append([-v] + ([a] if a is not None else []))
        prev = cur
    o = [None] + [prev[t] for t in range(1, T + 1)]
    return o
def lit_ge(o, t):          # literal for count >= t (None = false)
    if t <= 0: return True
    return o[t] if t < len(o) else None
Abits = {}
for k in range(1, 10):
    o = counter([e.x[k, i] for i in range(25)], 14)
    p = counter([e.y[k, j] for j in range(30)], 20)
    Ss = []
    for (r, c) in SHAPES:
        s = e.new(); Ss.append((s, r * c))
        cl.append([-s, o[r]]); cl.append([-s, p[c]])
        cl.append([-s, -o[r + 1]]) ; 
        if p[c + 1] is not None: cl.append([-s, -p[c + 1]])
        cl.append([s, -o[r], o[r + 1]] + ([-p[c]] if True else []) + ([p[c + 1]] if p[c + 1] is not None else []))
    cl.append([s for s, _ in Ss])                       # some area >= 34 shape (hyp 34 <= ar S)
    for a in range(len(Ss)):
        for b in range(a + 1, len(Ss)):
            cl.append([-Ss[a][0], -Ss[b][0]])
    A = {}
    for th in range(35, 55):
        v = e.new(); A[th] = v
        good = [s for s, ar in Ss if ar >= th]
        for s, ar in Ss:
            cl.append([-s, v] if ar >= th else [-s, -v])
    Abits[k] = A
for k in range(1, 6):
    for th in range(35, 49):
        cl.append([Abits[k][th]])                       # big slots: area >= 48
# sum over slots of (area - 34) <= 154
import os
SUMCAP = int(os.environ.get('SUMCAP', '154'))
if SUMCAP >= 0:
    e.atmost([Abits[k][th] for k in range(1, 10) for th in range(35, 55)], SUMCAP)
SUMMIN = int(os.environ.get('SUMMIN', '-1'))
if SUMMIN > 0:   # hyp 9 b <= 11 sum: sum >= 437, i.e. sum(area - 34) >= 131
    e.atleast([Abits[k][th] for k in range(1, 10) for th in range(35, 55)], SUMMIN)
NOG0 = __import__('os').environ.get('NOG') == '1'
if not NOG0:
    # uncovered counter
    us = []
    for (i, j) in e.target:
        u = e.new(); us.append(u)
        cl.append([u] + [e.lit('cell:%d:%d:%d' % (k, i, j)) for k in range(10)])
    U = counter(us, 110)
NOG = os.environ.get('NOG') == '1'
for th in ([] if NOG else range(34, 55)):
    t = 2 * th + 1
    if t <= 110:
        for k in range(1, 10):
            if th + 1 <= 54:
                cl.append([-U[t], Abits[k][th + 1]] if th + 1 >= 35 else [-U[t]])
    # th = 54: uncovered >= 109 impossible (min area <= 54)
if not NOG:
    cl.append([-U[109]])
for F, T in ((1, 6), (6, 10), (10, 12)):
    for k in range(F, T - 1):
        prev = None
        for i in range(e.R):
            a1, b1 = e.x[k, i], e.x[k + 1, i]
            pre = [] if prev is None else [-prev]
            cl.append(pre + [a1, -b1]); v = e.new()
            cl.append(pre + [-a1, -b1, v]); cl.append(pre + [a1, b1, v]); prev = v
e.write(out)
print('target', len(e.target), 'vars', e.nv, 'clauses', len(cl))

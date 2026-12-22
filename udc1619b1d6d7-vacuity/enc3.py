# driver (w5 dc1619b1d6d7): VACUITY CNF. slot 0 = H (3 rows, pin (2,18)), slots 1..9 = the 9 closed K boxes
# (slots 1..5 'big' area>=48: 4..10 rows, >=5 cols; slots 6..9 area>=34: 2..13 rows, >=3 cols), target = zeros minus A, B;
# at most GMAX target cells outside slot 0 and slots 1..9 (|G| <= 2 min ar <= 100). Lex order within 1..5 and within 6..9.
import sys, json
sys.path.insert(0, '.')
import encode_rect_cover_cnf as E
gmax = int(sys.argv[1]); out = sys.argv[2]
sp = {"K": 10, "style": "closed", "nonempty": True, "cover": False,
      "skip": [{"rows": [0,1,5,6,13,23], "cols": "closure"}, {"rows": [1,6,15,19], "cols": "closure"}],
      "clauses": [["x:0:2"], ["y:0:18"]],
      "atmost": [{"lits": ["x:0:*"], "k": 3}], "atleast": [{"lits": ["x:0:*"], "k": 3}]}
for k in range(1, 6):
    sp["atleast"] += [{"lits": ["x:%d:*" % k], "k": 4}, {"lits": ["y:%d:*" % k], "k": 5}]
    sp["atmost"] += [{"lits": ["x:%d:*" % k], "k": 10}]
for k in range(6, 10):
    sp["atleast"] += [{"lits": ["x:%d:*" % k], "k": 2}, {"lits": ["y:%d:*" % k], "k": 3}]
    sp["atmost"] += [{"lits": ["x:%d:*" % k], "k": 13}]
json.dump(sp, open(out + '.spec.json', 'w'))
e = E.Enc(sp)
e.build()
us = []
for (i, j) in e.target:
    u = e.new(); us.append(u)
    e.cl.append([u] + [e.lit('cell:%d:%d:%d' % (k, i, j)) for k in range(10)])
e.atmost(us, gmax)
for F, T in ((1, 6), (6, 10)):
    for k in range(F, T - 1):
        prev = None
        for i in range(e.R):
            a1, b1 = e.x[k, i], e.x[k + 1, i]
            pre = [] if prev is None else [-prev]
            e.cl.append(pre + [a1, -b1]); v = e.new()
            e.cl.append(pre + [-a1, -b1, v]); e.cl.append(pre + [a1, b1, v]); prev = v
e.write(out)
print('target', len(e.target), 'vars', e.nv, 'clauses', len(e.cl))

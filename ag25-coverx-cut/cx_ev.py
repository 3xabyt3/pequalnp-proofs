#!/usr/bin/env python3
"""cx_ev.py <split dir> — coverx_cut evidence check (python3 -I).  Exit 0 only on complete evidence:
  1 parent.lean (frozen copy of the task statement) parses; the LP model key equals the census key in cut.json;
  2 split.json children are exactly the row-chain children of cut.json (re-built from parent.lean), Split.lean = lean;
  3 the options of slot R t0 are re-enumerated from the 360,905 maximal blocks;
  4 every stored dual certificate (census/certs/*.npz) is re-checked against ALL maximal blocks (load <= 1 after
    scaling) and counts only when its bound > K; every option of every branch must lie in a checked group.
"""
import glob, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np  # noqa: E402
import cx_auto as CA  # noqa: E402
import cx_lp as X  # noqa: E402
import cx_parse as CP  # noqa: E402


def main(sd):
    t = time.time()
    cut = json.load(open(sd + '/cut.json'))
    spec = CP.parse(sd + '/parent.lean')
    t0, chain = cut['t0'], cut['chain']
    if CA.model_key(spec, t0) != cut['key']:
        print('EVIDENCE INCOMPLETE: model key differs from the census key'); return 1
    sp_ = json.load(open(sd + '/split.json'))
    kids = CA.children_for(spec, t0, chain)
    if sp_['children'] != kids:
        print('EVIDENCE INCOMPLETE: split.json children differ from the row-chain children'); return 1
    if os.path.exists(sd + '/Split.lean') and open(sd + '/Split.lean').read() != sp_['lean']:
        print('EVIDENCE INCOMPLETE: Split.lean differs from split.json lean'); return 1
    opts = X.options(spec, t0)
    fb = X.fbranches(spec)
    certs = sorted(glob.glob(cut['census'] + '/certs/*.npz'))
    nok, lbs, missing = 0, [], 0
    models = {}
    closed = {}
    for fi, br in enumerate(fb):
        M = X.Model(spec, t0, br)
        closed[fi] = set(opts) - set(X.branch_opts(spec, t0, br, opts))
        if M.void:
            closed[fi] = set(opts)
        else:
            models[fi] = M
    credit = X.credit_map(models)
    for c in certs:
        z = np.load(c)
        fi = int(z['fi'])
        if fi not in models:
            continue
        M = models[fi]
        G = [int(k) for k in z['G']]
        grow = bool(int(z['grow']))
        tgt = [bj for bj, gok in credit[fi] if bj == fi or gok or not grow]
        if all(set(G) <= closed[bj] for bj in tgt):
            continue
        gv = M.gcol(G) if grow else None
        if grow and gv is None:
            continue
        if int(z['ny']) != M.n + (gv is not None):
            continue
        lb = X.check_cert(M, G, z['yidx'], z['yval'], grow)
        if lb > M.K + CA.TOL:
            nok += 1; lbs.append(lb)
            for bj in tgt:
                closed[bj].update(G)
    for fi in range(len(fb)):
        miss = [o for o in opts if o not in closed[fi]]
        missing += len(miss)
        if miss:
            print(f'branch {fi} ({X.br_txt(fb[fi])}): {len(miss)} of {len(opts)} options without a checked certificate, '
                  f'e.g. {[X.g.bits(int(X.base()["P"][o])) for o in miss[:3]]}')
    if missing:
        print(f'EVIDENCE INCOMPLETE: {missing} (option, branch) pairs open'); return 1
    print(f'EVIDENCE complete: {len(opts)}/{len(opts)} options of R {t0} x {len(fb)} branches closed by {nok} '
          f're-checked certificates (min LB {min(lbs) if lbs else float("nan"):.4f} > K); children = row chain '
          f'{chain}; {time.time() - t:.0f} s')
    return 0


if __name__ == '__main__':
    sys.exit(main(os.path.abspath(sys.argv[1])))

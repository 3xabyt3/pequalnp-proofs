#!/usr/bin/env python3
"""cc_ev.py <split dir> — casecensus evidence check (python3 -I).  Exit 0 only on complete evidence:
  1 parent.lean (frozen task statement) matches the adapter named in cut.json; its model key = the census key;
  2 split.json children = the adapter's row-chain children rebuilt from parent.lean; Split.lean = split.json lean;
  3 the cases are re-enumerated (adapter count check);
  4 every stored certificate (census/certs/*.npz) is re-checked exactly by the adapter (check over its group plus
    its swept cases) and counts only when its value > K; every case of every branch must lie in a checked group.
"""
import glob, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, HERE + '/adapters'); sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import numpy as np  # noqa: E402
import cc_engine as E  # noqa: E402
import cc_auto as CA  # noqa: E402


def main(sd):
    t = time.time()
    cut = json.load(open(sd + '/cut.json'))
    kw = {k: cut[k] for k in ('t0',) if k in cut}
    try:
        an, pb = CA.match(sd + '/parent.lean', cut['adapter'], **kw)
    except E.NotShape as e:
        print(f'EVIDENCE INCOMPLETE: parent.lean does not match adapter {cut["adapter"]}: {e}'); return 1
    if pb.key != cut['key']:
        print('EVIDENCE INCOMPLETE: model key differs from the census key'); return 1
    sp_ = json.load(open(sd + '/split.json'))
    if sp_['children'] != pb.children(cut['chain']):
        print('EVIDENCE INCOMPLETE: split.json children differ from the row-chain children'); return 1
    if os.path.exists(sd + '/Split.lean') and open(sd + '/Split.lean').read() != sp_['lean']:
        print('EVIDENCE INCOMPLETE: Split.lean differs from split.json lean'); return 1
    opts = set(pb.cases)
    nb = len(pb.branches)
    closed = [set(pb.init_closed(bi)) for bi in range(nb)]
    nok, lbs = 0, []
    for c in sorted(glob.glob(cut['census'] + '/certs/*.npz')):
        z = np.load(c)
        fi = int(z['fi'])
        if fi >= nb:
            continue
        G = [int(k) for k in z['G']]
        sw = [int(k) for k in z['sweep']] if 'sweep' in z.files else []
        cert = {k: z[k] for k in z.files if k not in ('fi', 'G', 'lb', 'exact', 'sweep')}
        tgt = pb.credit(fi, cert)
        allg = [o for o in G + sw if o in opts]
        if all(set(allg) <= closed[bj] for bj in tgt) or not allg:
            continue
        if sw:
            lb = pb.check(fi, sorted(set(G + sw)), cert)
            K = pb.K(fi, sorted(set(G + sw)))
        else:
            lb, K = pb.check(fi, G, cert), pb.K(fi, G)
        if lb > K + E.TOL:
            nok += 1; lbs.append(lb - K)
            for bj in tgt:
                closed[bj].update(G if bj != fi else G + sw)
    missing = 0
    for fi in range(nb):
        miss = [o for o in pb.cases if o not in closed[fi]]
        missing += len(miss)
        if miss:
            print(f'branch {fi} ({pb.branch_txt(fi)}): {len(miss)} of {len(pb.cases)} cases without a checked certificate, '
                  f'e.g. {[pb.case_txt(o) for o in miss[:3]]}')
    if missing:
        print(f'EVIDENCE INCOMPLETE: {missing} (case, branch) pairs open'); return 1
    print(f'EVIDENCE complete [{an}]: {len(opts)}/{len(opts)} cases ({pb.case_desc()}) x {nb} branches closed by {nok} '
          f're-checked certificates (min margin over K {min(lbs) if lbs else float("nan"):.4f}); children = row chain '
          f'{cut["chain"]}; {time.time() - t:.0f} s')
    return 0


if __name__ == '__main__':
    sys.exit(main(os.path.abspath(sys.argv[1])))

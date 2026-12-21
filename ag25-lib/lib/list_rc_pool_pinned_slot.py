#!/usr/bin/env python3
# tool: reduced-cost pool of an AG25 pinned-slot cover LP from its --dual-out npz (solve_pinned_slot_group_lp): rc of every maximal block as a free box (cost 1) and as each pinned slot's option (cost 0 - slot dual); with LP value v and integer budget F, every column with rc > F - v is 0 in every integer solution of value <= F (reduced-cost fixing), so the kept pool is an exact restriction for a MIP / exact search
# in: --dual D.npz --fixed 'R:C;R' (same as the LP) --pins 'i,j;..' [--slot-not 'k:r;..' --slot-card 'k:n|k:<=n'] --free F [--out pool.json]   out: counts per slot + free, pool JSON {free: [[rowmask, colmask]..], slots: [[..]..], gap, obj}
# by: w5 2026-12-21 (ace2d37e128a)
import sys, json, argparse
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25 as g


def ints(s): return [int(t) for t in s.split(',') if t != '']
def rm(L): return sum(1 << int(i) for i in L)


def kv(s):
    out = {}
    for part in (s or '').split(';'):
        if part.strip():
            k, v = part.split(':', 1); out.setdefault(int(k), []).append(v)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--dual', required=True); ap.add_argument('--fixed', required=True); ap.add_argument('--pins', required=True)
    ap.add_argument('--slot-not', default=''); ap.add_argument('--slot-card', default='')
    ap.add_argument('--free', type=float, required=True); ap.add_argument('--out', default='')
    a = ap.parse_args()
    d = np.load(a.dual); keep = d['keep']; ineq = d['ineq']; eq = d['eq']; obj = float(d['obj']); nk = len(keep)
    Z = sorted(g.ZEROS)
    Y = np.zeros(750); Y[[Z[k] for k in keep]] = -ineq[:nk]; Y = Y.reshape(25, 30)
    u = -ineq[nk:nk + 25]; v = -ineq[nk + 25:nk + 55]
    allb = list(g.blocks()); nb = len(allb)
    Rm = np.array([[b[0] >> i & 1 for i in range(25)] for b in allb], float)
    Cm = np.array([[b[1] >> j & 1 for j in range(30)] for b in allb], float)
    load = ((Rm @ Y) * Cm).sum(1) + Rm @ u + Cm @ v
    gap = a.free - obj
    pins = [tuple(ints(p)) for p in a.pins.split(';')]
    nots = {k: rm(sum((ints(x) for x in vs), [])) for k, vs in kv(a.slot_not).items()}
    card = {}
    for k, vs in kv(a.slot_card).items():
        s = vs[0]; card[k] = (s[:2], int(s[2:])) if s[:2] in ('<=', '>=') else ('==', int(s))
    pc = lambda x: bin(x).count('1')
    rcf = 1 - load; free = [n for n in range(nb) if rcf[n] <= gap + 1e-9]
    print('LP %.6f budget %g gap %.6f' % (obj, a.free, gap))
    print('free pool %d of %d (rc <= gap); rc min %.4f' % (len(free), nb, rcf.min()))
    slots = []
    for k, p in enumerate(pins):
        ok = []
        for n, b in enumerate(allb):
            if not (b[0] >> p[0] & 1 and b[1] >> p[1] & 1): continue
            if k in nots and b[0] & nots[k]: continue
            if k in card:
                op, m = card[k]; c = pc(b[0])
                if not {'==': c == m, '<=': c <= m, '>=': c >= m}[op]: continue
            ok.append(n)
        rc = {n: -load[n] - eq[k] for n in ok}
        kept = [n for n in ok if rc[n] <= gap + 1e-9]
        print('slot %d pin %s: %d of %d options kept' % (k, p, len(kept), len(ok)))
        slots.append(kept)
    if a.out:
        json.dump({'obj': obj, 'gap': gap, 'free': [list(allb[n]) for n in free], 'slots': [[list(allb[n]) for n in s] for s in slots]}, open(a.out, 'w'))


if __name__ == '__main__':
    main()

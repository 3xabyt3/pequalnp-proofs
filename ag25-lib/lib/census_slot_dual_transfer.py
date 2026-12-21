#!/usr/bin/env python3
# tool: AG25 one-variable option census with weak-duality transfer: for each option X of one box (closed row set, list file) the residual pinned-slot LP (solve_pinned_slot_group_lp copy, X added to --fixed) must exceed THR; the optimal dual of one solved option bounds EVERY other option X' (cells X' covers dropped, row/col needs recomputed; y >= 0 so the dual stays feasible), so one LP closes many options; greedy rounds re-solve the open option with the highest bound; sharded, resumable (duals dir shared by shards)
# in: --opts FILE (one option per line 'r,r,..', or several boxes 'r,r;r,r' = a joint option, e.g. (R0,R1) pairs; any npz in DIR/duals from an LP with the same slots/free columns is reused) --base 'R:C;R' (fixed boxes without X) --lp psg.py (copy of tools/lib/lp/solve_pinned_slot_group_lp.py) --lp-args "<--pins .. --slot-card .. --free F --deg D ...>" --deg D --thr F --state DIR [--shard S --nshards N --rounds K --time SECS --timeout 900]   out: DIR/duals/*.npz, DIR/solved_S.tsv (option, LP value), DIR/log_S.txt, DIR/best_S.npy (per-option best bound), final 'CLOSED n/N LOW [..] OPEN m'
# by: w5 2026-12-21 (ace2d37e128a, multi-box options; generalises w5/u7c09 xfer.py + rounds.py)
import sys, os, time, glob, argparse, subprocess, shlex
import numpy as np
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__))); import ag25 as g


def ints(s):
    return [int(x) for x in s.replace(' ', '').split(',') if x != '']


def rm(xs):
    return sum(1 << i for i in xs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--opts', required=True); ap.add_argument('--base', required=True)
    ap.add_argument('--lp', required=True); ap.add_argument('--lp-args', required=True)
    ap.add_argument('--deg', type=int, default=3); ap.add_argument('--thr', type=float, required=True)
    ap.add_argument('--state', required=True); ap.add_argument('--shard', type=int, default=0); ap.add_argument('--nshards', type=int, default=1)
    ap.add_argument('--rounds', type=int, default=100000); ap.add_argument('--time', type=float, default=1e9)
    ap.add_argument('--timeout', type=int, default=900); ap.add_argument('--eps', type=float, default=1e-6)
    a = ap.parse_args()
    t0 = time.time(); os.makedirs(a.state + '/duals', exist_ok=True)
    opts = [[ints(b) for b in l.split(';')] for l in open(a.opts).read().split()]
    N = len(opts)
    base = []
    for f in a.base.split(';'):
        if ':' in f:
            r, c = f.split(':'); base.append((rm(ints(r)), rm(ints(c))))
        else:
            base.append(g.box(rm(ints(f))))
    F0 = np.zeros(750, bool); d0 = np.zeros(25); e0 = np.zeros(30)
    for b in base:
        for c in g.cells(b): F0[c] = True
        d0 += [b[0] >> p & 1 for p in range(25)]; e0 += [b[1] >> j & 1 for j in range(30)]
    X = np.zeros((N, 750), bool); RX = np.zeros((N, 25)); CX = np.zeros((N, 30))
    for n, o in enumerate(opts):
        for bo in o:
            b = g.box(rm(bo))
            for c in g.cells(b): X[n, c] = True
            RX[n] += [b[0] >> p & 1 for p in range(25)]; CX[n] += [b[1] >> j & 1 for j in range(30)]
    Z = sorted(g.ZEROS)
    keyof = lambda o: ';'.join(','.join(map(str, b)) for b in o)
    fkey = lambda k: k.replace(',', '_').replace(';', '-')
    idx = {keyof(o): n for n, o in enumerate(opts)}

    def bound(f):
        d = np.load(f); keep = d['keep']; ineq = d['ineq']; nk = len(keep)
        y = np.zeros(750)
        y[[Z[k] for k in keep]] = -ineq[:nk]
        y[F0] = 0
        u = -ineq[nk:nk + 25]; v = -ineq[nk + 25:nk + 55]
        s = float(d['eq'].sum()) + y.sum() - np.concatenate([X[i:i + 4096].astype(float) @ y for i in range(0, N, 4096)])
        s += np.maximum(0, a.deg - d0 - RX) @ u + np.maximum(0, a.deg - e0 - CX) @ v
        return s, float(d['obj'])

    best = np.full(N, -np.inf); loaded = set(); solved = {}
    for f in glob.glob(a.state + '/solved_*.tsv'):
        for l in open(f):
            o, v = l.split()
            if o in idx: solved[idx[o]] = float(v)
    log = open('%s/log_%d.txt' % (a.state, a.shard), 'a')
    P = lambda m: (print(m, flush=True), print(m, file=log, flush=True))

    def refresh():
        for f in sorted(glob.glob(a.state + '/duals/*.npz')):
            if f in loaded: continue
            loaded.add(f)
            s, obj = bound(f); np.maximum(best, s, out=best)
            o = os.path.basename(f)[:-4].replace('_', ',').replace('-', ';')
            if o in idx and abs(s[idx[o]] - obj) > 1e-5:
                P('WARN self-check %s bound %.6f obj %.6f' % (o, s[idx[o]], obj))
    refresh()
    P('start shard %d/%d: %d options, %d duals loaded, closed %d' % (a.shard, a.nshards, N, len(loaded), int((best > a.thr + a.eps).sum())))
    for rnd in range(a.rounds):
        if time.time() - t0 > a.time: break
        refresh()
        open_ = [n for n in range(N) if best[n] <= a.thr + a.eps and n not in solved and n % a.nshards == a.shard]
        if not open_: break
        n = max(open_, key=lambda n: best[n]); o = keyof(opts[n]); df = '%s/duals/%s.npz' % (a.state, fkey(o))
        cmd = ['python3', '-I', a.lp, '--fixed', a.base + ';' + o, '--dual-out', df + '.tmp.npz'] + shlex.split(a.lp_args)
        t = time.time()
        try:
            out = subprocess.run(cmd, capture_output=True, text=True, timeout=a.timeout).stdout
        except subprocess.TimeoutExpired:
            P('round %d option %s TIMEOUT' % (rnd, o)); solved[n] = float('nan'); continue
        line = [l for l in out.split('\n') if 'MIN FREE' in l]
        v = float(line[0].split()[3]) if line else float('nan'); solved[n] = v
        with open('%s/solved_%d.tsv' % (a.state, a.shard), 'a') as f:
            print(o, v, file=f)
        if os.path.exists(df + '.tmp.npz'):
            os.replace(df + '.tmp.npz', df)
        refresh(); np.save('%s/best_%d.npy' % (a.state, a.shard), best)
        P('%s round %d option %s LP %.4f%s %.0fs closed %d/%d' % (time.strftime('%H:%M:%S'), rnd, o, v, ' LOW' if not v > a.thr + a.eps else '', time.time() - t, int((best > a.thr + a.eps).sum()), N))
    refresh(); np.save('%s/best_%d.npy' % (a.state, a.shard), best)
    low = [keyof(opts[n]) for n, v in solved.items() if not v > a.thr + a.eps]
    nopen = int(((best <= a.thr + a.eps) & np.array([n not in solved for n in range(N)])).sum())
    P('CLOSED %d/%d LOW %s OPEN %d' % (int((best > a.thr + a.eps).sum()), N, low, nopen))


if __name__ == '__main__':
    main()

"""screenwit.solve: CEGAR loop (lazy words, exact check, score repair, modulus widening) around CaDiCaL."""
import os, subprocess, time, json, tempfile
import model
from enc import Encoder

CADICAL = '/usr/bin/cadical'

def structural_probe(spec, enc, allc, core, samples=3, seed=11):
    import random
    rnd = random.Random(seed)
    zero = None
    for _ in range(samples):
        W = enc.decode({})  # shape (all zeros) then randomise every free parameter
        def R(): return rnd.randint(-40, 40)
        for s in 'AB':
            S = W[s]
            S['N'] = [[R() for _ in range(3)] for _ in range(3)] if not any(e[0] == 'N' and e[1] == s and e[2] == 'z' for e in spec['extras']) else S['N']
            S['u'] = [R() for _ in range(3)]; S['v'] = [R() for _ in range(3)]
            S['a'] = [[[R() for _ in range(3)] for _ in range(2)] for _ in range(3)]
            S['b'] = [[[R() for _ in range(3)] for _ in range(2)] for _ in range(3)]
            S['h'] = [[R(), R()] for _ in range(3)]
        W.pop('P', None); W.pop('Q', None)
        W['C'] = [[[R() for _ in range(3)] for _ in range(3)] for _ in range(3)]
        sp2 = dict(spec, score='full')
        M = model.mats(sp2, W)
        ws = sorted({w for (w, c, k) in allc})
        al, be = model.states(sp2, M, W, ws)
        zs = {(w, c) for (w, c, k) in allc if k == 'acc' and model.zval(sp2, W, al[w], be[w], c) == 0}
        zero = zs if zero is None else zero & zs
        if not zero: return []
    return [(w, c, 'acc') for (w, c) in sorted(zero)]

def model_fmt(w):
    names = ['n', 't', 'K0', 'D0', 'K1', 'D1', 'K2', 'D2']
    return '[' + ','.join(names[e] for e in w) + ']'

def run_cadical(f, path, timeout, extra_units=()):
    f.write(path, [[u] for u in extra_units])
    t0 = time.time()
    p = subprocess.run([CADICAL, '-q', '-t', str(max(1, int(timeout))), path], capture_output=True, text=True)
    dt = time.time() - t0
    if p.returncode == 20: return 'UNSAT', None, dt
    if p.returncode != 10: return 'UNKNOWN', None, dt
    val = {}
    for ln in p.stdout.splitlines():
        if ln.startswith('v '):
            for t in ln[2:].split():
                t = int(t)
                if t: val[abs(t)] = t > 0
    return 'SAT', val, dt

def run_cubes(f, path, timeout, cube_vars, cores):
    """one instance split into 2^k cubes on the given vars, <= cores CaDiCaL processes at a time.
    SAT as soon as one cube is SAT; UNSAT iff every cube is UNSAT."""
    import itertools
    f.write(path)
    cubes = list(itertools.product((1, -1), repeat=len(cube_vars)))
    t0 = time.time(); running = []; status = 'UNSAT'; queue = list(range(len(cubes)))
    try:
        while queue or running:
            while queue and len(running) < cores:
                i = queue.pop(0); cp = path + f'.cube{i}'
                with open(cp, 'w') as g:
                    # assumption units appended to a copy (cadical CLI has no assumptions)
                    g.write(open(path).read().replace('p cnf %d %d' % (f.nv, len(f.cls)), 'p cnf %d %d' % (f.nv, len(f.cls) + len(cube_vars)), 1))
                    for s, v in zip(cubes[i], cube_vars): g.write('%d 0\n' % (s * v))
                left = max(1, int(timeout - (time.time() - t0)))
                outf = open(cp + '.out', 'w')
                running.append((i, cp, subprocess.Popen([CADICAL, '-q', '-t', str(left), cp], stdout=outf, text=True)))
                outf.close()
            time.sleep(0.2)
            for item in running[:]:
                i, cp, p = item
                if p.poll() is None: continue
                running.remove(item); out = open(cp + '.out').read(); os.unlink(cp); os.unlink(cp + '.out')
                if p.returncode == 10:
                    val = {}
                    for ln in out.splitlines():
                        if ln.startswith('v '):
                            for t in ln[2:].split():
                                t = int(t)
                                if t: val[abs(t)] = t > 0
                    return 'SAT', val, time.time() - t0
                if p.returncode != 20: status = 'UNKNOWN'
    finally:
        for i, cp, p in running:
            p.kill(); p.wait()
            for fn in (cp, cp + '.out'):
                try: os.unlink(fn)
                except OSError: pass
    return status, None, time.time() - t0

def search(spec, bits=2, W=12, core=3, timeout=600, workdir=None, log=print, eager=False, maxiter=200, sbits=None, hbits=None, cores=1, primes=(), vlo=None, vhi=None, gauge=True, init=1, polish=True, Wacc=12):
    """returns dict(status=FOUND|UNSAT|TIMEOUT|GIVEUP, witness, stats)"""
    t0 = time.time()
    enc = Encoder(spec, bits=bits, W=W, sbits=sbits, hbits=hbits, primes=primes, lo=vlo, hi=vhi, gauge=gauge, Wacc=Wacc)
    allc = enc.conds(core)
    active = [c for c in allc if eager or len(c[0]) <= init]
    # structural probe: clean conditions whose score vanishes at random large parameters are probably identically 0;
    # add them first (constant folding then decides them exactly)
    sus = structural_probe(spec, enc, allc, core)
    if sus: log(f'  structural probe: {len(sus)} clean conditions vanish at random points; added first')
    active = sus + [c for c in active if c not in sus]
    for (w, c, k) in active: enc.add_word(w, c, k)
    workdir = workdir or tempfile.mkdtemp(prefix='screenwit_')
    path = os.path.join(workdir, 'q.cnf')
    import atexit, shutil
    atexit.register(shutil.rmtree, workdir, True)
    widened = set(); it = 0; last = None
    stats = {'conds_total': len(allc), 'iters': 0}
    while True:
        it += 1
        left = timeout - (time.time() - t0)
        if left <= 1: return dict(status='TIMEOUT', stats=stats, time=time.time() - t0)
        cap = left if last is None else min(left, max(60, 0.35 * timeout))
        if cores > 1:
            cv = [bv.bits[-1] for name, bv in enc.params.items() if name[0] in 'PQC' and not isinstance(bv.bits[-1], bool)][:3]
            st, val, dt = run_cubes(enc.f, path, cap, cv, cores)
        else:
            st, val, dt = run_cadical(enc.f, path, cap)
        stats.update(iters=it, vars=enc.f.nv, clauses=len(enc.f.cls), active=len(enc.words_done))
        log(f'  iter {it}: {st} in {dt:.1f}s  vars={enc.f.nv} clauses={len(enc.f.cls)} active={len(enc.words_done)}')
        if st == 'UNSAT':
            sv = getattr(enc, 'structural', [])
            if sv: stats['structural'] = [(model_fmt(w), c, why) for w, c, why in sv[:3]]
            return dict(status='UNSAT', stats=stats, time=time.time() - t0)
        if st == 'UNKNOWN':
            left = timeout - (time.time() - t0)
            if last is not None and polish and left > 60:
                log(f'  CEGAR stalled; exact LNS polish from the last model ({stats.get("last_viol")} violations) for {left:.0f}s')
                r = lns(spec, last, bits=max(3, bits), W=W, core=core, timeout=left, round_time=min(90, left / 3), log=log, kmin=1, kmax=3, par=cores)
                stats['lns_best'] = r['best_viol']; stats['lns_rounds'] = r['stats']['rounds']
                if r['status'] == 'FOUND': return dict(status='FOUND', witness=r['witness'], stats=stats, time=time.time() - t0)
            return dict(status='TIMEOUT', stats=stats, time=time.time() - t0)
        Wt = enc.decode(val)
        viol = model.check(spec, Wt, core)
        stats['last_viol'] = len(viol); last = Wt
        if not viol:
            return dict(status='FOUND', witness=Wt, stats=stats, time=time.time() - t0)
        W2 = model.repair_scores(spec, Wt, core, tries=20) if timeout - (time.time() - t0) > 30 else None
        if W2 is not None and not model.check(spec, W2, core):
            log('  score repair succeeded')
            return dict(status='FOUND', witness=W2, stats=stats, time=time.time() - t0)
        nonword = [v for v in viol if v[0] != 'word']
        if nonword: raise RuntimeError('non-word violation in SAT model (encoding bug?): %r' % nonword[:3])
        new = 0; spur = 0
        for v in viol:
            w, c = v[1], v[2]; kind = 'acc' if model.clean(w, c) else 'rej'
            if (w, c, kind, None) not in enc.words_done:
                enc.add_word(w, c, kind); new += 1
            elif kind == 'rej':
                # spurious modulo the active channels: add the next prime channel for this word, exact width last
                for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                    if p in enc.primes: continue
                    if enc.add_word_prime(w, c, p): spur += 1; break
                else:
                    if (w, c) not in widened:
                        enc.add_word(w, c, kind, cap=enc.EX * 2); widened.add((w, c)); spur += 1
            if new >= 40: break
        log(f'  {len(viol)} violations; added {new} words, widened {spur}')
        if new == 0 and spur == 0:
            return dict(status='GIVEUP', stats=stats, time=time.time() - t0, note='no progress')
        if it >= maxiter: return dict(status='GIVEUP', stats=stats, time=time.time() - t0)


# ---------------------------------------------------------------- LNS (exact, violation-decreasing)
def param_groups(spec):
    g = []
    for s in 'AB':
        g += [(s + '.N',), (s + '.u', s + '.v')]
        for c in range(3): g.append((f'{s}.a{c}', f'{s}.b{c}', f'{s}.h{c}'))
    g += [('x', 'y')]
    g += [(f'C{c}',) for c in range(3)]
    return g

def lns(spec, start, bits=3, W=12, primes=(), core=3, timeout=600, round_time=30, seed=1, log=print, kmin=2, kmax=4, workdir=None, with_scores=True, par=1):
    """large-neighbourhood search: free a few parameter groups, fix the rest to the current point, and ask CaDiCaL
    for an assignment with strictly fewer violated (word, colour) conditions (relaxation literals + at-most-K).
    Every accepted point is re-checked exactly; returns FOUND only for an exact witness."""
    import random
    rnd = random.Random(seed); t0 = time.time()
    workdir = workdir or tempfile.mkdtemp(prefix='screenwit_lns_'); path = os.path.join(workdir, 'n.cnf')
    import atexit, shutil
    atexit.register(shutil.rmtree, workdir, True)
    cur = start
    def score(Wt):
        v = model.check(spec, Wt, core)
        return sum(1 for t in v if t[0] == 'word') + 1000 * sum(1 for t in v if t[0] != 'word')
    cv = score(cur); log(f'  lns start: {cv} violations')
    curC = model.pq_to_c(cur) if 'P' in cur else cur
    groups = param_groups(spec); rounds = 0
    probe = Encoder(spec, bits=bits, W=1, gauge=False)
    names = list(probe.params)
    def pick():
        k = rnd.randint(kmin, kmax)
        if rnd.random() < 0.5:
            vio = [t for t in model.check(spec, cur, core) if t[0] == 'word']
            cols = {t[2] for t in vio} | {model.LET[e][0] for t in vio for e in t[1] if model.LET[e][0] is not None}
            pool = [g for g in groups if any(g[0].endswith(f'{c}') for c in cols)] or groups
            free = rnd.sample(pool, min(k, len(pool)))
            if len(free) < k: free += rnd.sample([g for g in groups if g not in free], k - len(free))
        else:
            free = rnd.sample(groups, k)
        if with_scores:
            free = [g for g in free if not g[0].startswith('C')][:max(1, k - 1)] + [g for g in groups if g[0].startswith('C')]
        return free
    def build(free):
        from cnf import need_bits
        fixed = {n: getv(curC, n) for n in names if not any(n.startswith(pfx) for grp in free for pfx in grp)}
        cmax = max(abs(t) for Cc in curC['C'] for r in Cc for t in r) if 'C' in curC else 1
        sb = min(10, max(bits, need_bits(-cmax, cmax)))
        enc = Encoder(spec, bits=bits, W=W, gauge=False, primes=primes, fixed=fixed, sbits=sb)
        enc.relax = []
        for (w, c, kd) in enc.conds(core): enc.add_word(w, c, kd)
        if cv < 1000: enc.atmost([r for r, _ in enc.relax], cv - 1)
        return enc
    while cv > 0 and time.time() - t0 < timeout:
        rounds += 1
        frees = [pick() for _ in range(par)]
        encs = [build(fr) for fr in frees]
        left = timeout - (time.time() - t0)
        if left < 2: break
        procs = []
        for i, enc in enumerate(encs):
            p = path + f'.{i}'; enc.f.write(p); outf = open(p + '.out', 'w')
            procs.append((enc, p, subprocess.Popen([CADICAL, '-q', '-t', str(max(1, int(min(round_time, left)))), p], stdout=outf, text=True)))
            outf.close()
        best = None
        for enc, p, pr in procs:
            pr.wait()
            if pr.returncode == 10:
                val = {}
                for ln in open(p + '.out'):
                    if ln.startswith('v '):
                        for t in ln[2:].split():
                            t = int(t)
                            if t: val[abs(t)] = t > 0
                Wt = enc.decode(val); nv = score(Wt)
                if nv >= cv:
                    W2 = model.repair_scores(spec, Wt, core, tries=20)
                    if W2 is not None and score(W2) < nv: Wt, nv = W2, score(W2)
                if best is None or nv < best[0]: best = (nv, Wt, enc)
            for fn in (p, p + '.out'):
                try: os.unlink(fn)
                except OSError: pass
        if best and best[0] < cv:
            cv, cur = best[0], best[1]
            curC = model.pq_to_c(cur) if 'P' in cur else cur
            log(f'  lns round {rounds} ({time.time() - t0:.0f}s): {cv} violations')
    st = 'FOUND' if cv == 0 else 'TIMEOUT'
    return dict(status=st, witness=cur if cv == 0 else None, best=cur, best_viol=cv, time=time.time() - t0, stats={'rounds': rounds})

def getv(Wt, name):
    if name[0] in 'xy' and len(name) == 2: return Wt[name[0]][int(name[1])]
    if name[0] in 'PQ': return Wt[name[0]][int(name[1])][int(name[2])][int(name[3])]
    if name[0] == 'C': return Wt['C'][int(name[1])][int(name[2])][int(name[3])]
    s, rest = name.split('.'); S = Wt[s]
    if rest[0] == 'N': return S['N'][int(rest[1])][int(rest[2])]
    if rest[0] in 'uv': return S[rest[0]][int(rest[1])]
    if rest[0] in 'ab': return S[rest[0]][int(rest[1])][int(rest[2])][int(rest[3])]
    if rest[0] == 'h': return S['h'][int(rest[1])][int(rest[2])]

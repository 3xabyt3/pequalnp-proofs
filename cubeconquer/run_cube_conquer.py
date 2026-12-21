#!/usr/bin/env python3
# tool: checkpointed, resumable cube-and-conquer for an UNSAT-expected CNF: march_cu cubes (or a given .icnf), optional sound LP filter per cube (rectangle-cover CNFs, LP certificate kept), CaDiCaL 3.1.1 --factor=0 --lrat per cube with a wall cap, timeouts re-cubed deeper (march_cu on CNF+cube) up to a level limit; per-cube LRAT size + Lean-size flag, small LRATs optionally kept; <= 4 workers, absolute nice 19, yields to any foreign SAT process
# in: RUN_DIR --cnf F.cnf [--cubes F.icnf | --depth 10] [--lp rect-cover --map F.cnf.map] [--cap 60] [--recube-depth 4] [--max-level 3] [--workers 4] [--seed FILE] ... ; later just RUN_DIR (resume) ; status RUN_DIR ; touch RUN_DIR/STOP to stop   out: RUN_DIR/{README.txt,results.tsv,summary.json,lpcert/,children/,lrat/,sat/}; exit 0 (3 if a cube is SAT)
# by: linux-cc-build 2026-12-21 (owner job (c): standard next step after a [budget] SAT timeout; tested on w5 6f84 f0)
"""Copy the whole directory first (it imports filter_cube_lp_rect_cover.py from its own folder):
    cp -r tools/lib/sat/cubeconquer work/scratch/wN/<unit>/
Usage (one command; the same command resumes):
    python3 -I CC/run_cube_conquer.py RUN --cnf f.cnf [--map f.cnf.map --lp rect-cover] [--depth 10 | --cubes c.icnf]
    python3 -I CC/run_cube_conquer.py RUN                      # resume with the saved config
    python3 -I CC/run_cube_conquer.py RUN --max-level 5        # resume and re-cube old open leaves deeper
    python3 -I CC/run_cube_conquer.py status RUN               # print progress, rewrite README.txt
    python3 -I CC/run_cube_conquer.py cubecnf RUN c3.1.2 x.cnf # the CNF + cube units a kept lrat/c3.1.2.lrat refers to
    touch RUN/STOP                                             # stop now (running cubes are killed, rerun on resume)
See README.md in this directory for the cube life cycle, result columns and how to add an LP filter for other encodings.
"""
import os, sys, json, time, heapq, signal, subprocess, resource, hashlib, argparse, gzip, shutil, random
from concurrent.futures import ProcessPoolExecutor, FIRST_COMPLETED, wait
import multiprocessing as mp

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.environ.get('CC_TOOLS', os.path.join(HERE, 'bin'))
SAT_COMMS = {'cadical', 'cadical-3.1.1', 'cadical-1.7.3', 'kissat', 'march_cu', 'cryptominisat5', 'lingeling',
             'glucose', 'minisat'}
DEFAULTS = dict(cnf=None, map=None, lp='none', cubes=None, depth=10, cap=60.0, recube_depth=4, max_level=3,
                workers=4, nice=19, mem_kb=4000000, lean_limit=5000000, keep_lrat_max=0, lrat=True, lp_time=30.0,
                march_time=900.0, area_min=None, lp_rows=None, cadical=TOOLS + '/cadical-3.1.1',
                march=TOOLS + '/march_cu', stop_on_sat=True, seed=None, probe=0.0)
COLS = ['id', 'level', 'status', 'wall', 'cpu', 'conflicts', 'lrat_bytes', 'lean_ok', 'lp', 'lp_s', 'nchild',
        'nlits', 'lits']
CLOSED = {'UNSAT', 'LP', 'LPX', 'MARCH_UNSAT', 'PRIOR_UNSAT'}


def utc():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def key(cid):
    return tuple(int(t) for t in cid[1:].split('.'))


def set_abs_nice(n):
    cur = os.getpriority(os.PRIO_PROCESS, 0)
    if n > cur:
        os.nice(n - cur)


def foreign_sat(run_tag):
    """pids of SAT-solver processes that are not ours (no CC_RUN=<tag> in their environment)"""
    out = []
    for d in os.listdir('/proc'):
        if not d.isdigit():
            continue
        try:
            comm = open('/proc/%s/comm' % d).read().strip()
            if comm not in SAT_COMMS:
                continue
            env = open('/proc/%s/environ' % d, 'rb').read()
            if ('CC_RUN=' + run_tag).encode() not in env.split(b'\0'):
                out.append(int(d))
        except OSError:
            pass
    return out


def our_procs(run_tag):
    out = []
    for d in os.listdir('/proc'):
        if d.isdigit() and int(d) != os.getpid():
            try:
                env = open('/proc/%s/environ' % d, 'rb').read()
                comm = open('/proc/%s/comm' % d).read().strip()
                if ('CC_RUN=' + run_tag).encode() in env.split(b'\0') and comm in SAT_COMMS:
                    out.append(int(d))
            except OSError:
                pass
    return out


def write_cnf_with_cube(src_lines, hdr, lits, path):
    nv, nc = hdr
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, nc + len(lits)))
        f.write(src_lines)
        for l in lits:
            f.write('%d 0\n' % l)


# ---------------------------------------------------------------- worker side ---------------------------------
W = {}


def init_worker(run):
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    cfg = json.load(open(os.path.join(run, 'config.json')))
    W['run'] = run
    W['cfg'] = cfg
    W['tag'] = cfg['tag']
    os.environ['CC_RUN'] = cfg['tag']
    body = []
    hdr = None
    with open(os.path.join(run, 'input.cnf')) as f:
        for line in f:
            if line.startswith('p cnf'):
                t = line.split()
                hdr = (int(t[2]), int(t[3]))
            elif line.strip() and not line.startswith('c'):
                body.append(line if line.endswith('\n') else line + '\n')
    W['body'] = ''.join(body)
    W['hdr'] = hdr
    W['lp'] = None
    if cfg['lp'] == 'rect-cover':
        sys.path.insert(0, HERE)
        from filter_cube_lp_rect_cover import RectCoverLP
        ex = json.load(open(cfg['lp_rows'])) if cfg.get('lp_rows') else None
        W['lp'] = RectCoverLP(os.path.join(run, 'input.cnf'), os.path.join(run, 'input.map'),
                              os.path.join(run, 'universe.npz'), cfg.get('area_min'), ex)


def wait_slot():
    """yield to foreign SAT processes; return seconds waited (or -1 if STOP appeared)"""
    t0 = time.time()
    while True:
        if os.path.exists(os.path.join(W['run'], 'STOP')):
            return -1
        f = foreign_sat(W['tag']) if not os.environ.get('CC_NO_YIELD_TEST') else []   # env switch: dry tests with a fake solver only
        if not f:
            return time.time() - t0
        time.sleep(15)


def limits():
    m = W['cfg']['mem_kb'] * 1024
    resource.setrlimit(resource.RLIMIT_AS, (m, m))


def run_proc(cmd, log, cap):
    """run cmd with a wall cap (SIGTERM, then SIGKILL after 10 s); returns rc (124 on cap), wall, cpu"""
    ru0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    t0 = time.time()
    with open(log, 'w') as lf:
        p = subprocess.Popen(cmd, stdout=lf, stderr=subprocess.STDOUT, preexec_fn=limits)
        capped = False
        try:
            rc = p.wait(timeout=cap)
        except subprocess.TimeoutExpired:
            capped = True
            p.send_signal(signal.SIGTERM)
            try:
                p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
            rc = 124
    ru1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (ru1.ru_utime - ru0.ru_utime) + (ru1.ru_stime - ru0.ru_stime)
    if not capped and rc < 0:
        rc = 128 - rc
    return rc, time.time() - t0, cpu


def do_task(task):
    cfg, run = W['cfg'], W['run']
    cid, lits, level = task['id'], task['lits'], task['level']
    out = {'id': cid, 'level': level, 'lits': lits, 'status': '', 'wall': 0.0, 'cpu': 0.0, 'conflicts': -1,
           'lrat_bytes': -1, 'lean_ok': '-', 'lp': '-', 'lp_s': 0.0, 'nchild': 0, 'yield_s': 0.0}
    tmp = os.path.join(run, 'tmp', cid)
    def cdcl(cap):
        ws = wait_slot()
        if ws < 0:
            out['status'] = 'KILLED'
            return
        out['yield_s'] += ws
        write_cnf_with_cube(W['body'], W['hdr'], lits, tmp + '.cnf')
        cmd = [cfg['cadical'], '--factor=0', '--no-binary', tmp + '.cnf']
        if cfg['lrat']:
            cmd[1:1] = ['--lrat=true']
            cmd.append(tmp + '.lrat')
        rc, wall, cpu = run_proc(cmd, tmp + '.log', cap)
        out['wall'] += wall
        out['cpu'] += cpu
        conf = -1
        model = []
        for line in open(tmp + '.log'):
            if line.startswith('c conflicts:'):
                conf = int(line.split()[2])
            elif line.startswith('v '):
                model.append(line)
        out['conflicts'] = conf
        if cfg['lrat'] and os.path.exists(tmp + '.lrat'):
            out['lrat_bytes'] = os.path.getsize(tmp + '.lrat')
        if rc == 20:
            out['status'] = 'UNSAT'
            if cfg['lrat']:
                out['lean_ok'] = 'yes' if out['lrat_bytes'] <= cfg['lean_limit'] else 'no'
                if out['lrat_bytes'] <= cfg['keep_lrat_max']:
                    shutil.move(tmp + '.lrat', os.path.join(run, 'lrat', cid + '.lrat'))
        elif rc == 10:
            out['status'] = 'SAT'
            with open(os.path.join(run, 'sat', cid + '.model'), 'w') as f:
                f.write('c cube %s\n' % ' '.join(map(str, lits)))
                f.writelines(model)
        elif rc == 124:
            out['status'] = 'TIMEOUT'
        elif rc in (137, 143, 9, 15) and os.path.exists(os.path.join(run, 'STOP')):
            out['status'] = 'KILLED'
        else:
            out['status'] = 'ERR'
            out['err'] = 'rc %d' % rc
        for e in ('.cnf', '.lrat', '.log'):
            if os.path.exists(tmp + e):
                os.remove(tmp + e)

    use_lp = W['lp'] is not None and not task.get('skip_lp')
    # 0. optional short CDCL probe before the LP (--probe S): easy cubes close without paying for the LP
    probe = cfg.get('probe') or 0
    if probe > 0 and use_lp and not task.get('skip_sat') and not task.get('lp_only'):
        cdcl(probe)
        if out['status'] != 'TIMEOUT':
            return out
        out['status'] = ''
        out['lrat_bytes'] = -1
        out['probe_s'] = out['wall']
    # 1. LP filter
    if use_lp:
        r = W['lp'].check(lits, cfg['lp_time'])
        out['lp'] = r['status']
        out['lp_s'] = r['time']
        if r['status'] == 'REFUTED':
            out['status'] = 'LPX' if cfg.get('area_min') is not None else 'LP'
            with gzip.open(os.path.join(run, 'lpcert', cid + '.json.gz'), 'wt') as f:
                json.dump(r['cert'], f)
            return out
        if task.get('lp_only'):
            out['status'] = 'LP_OPEN'
            return out
    # 2. CDCL
    if not task.get('skip_sat'):
        cdcl(cfg['cap'])
        if out['status'] != 'TIMEOUT':
            return out
    else:
        out['status'] = 'TIMEOUT'
        out['wall'] = -1
    # 3. re-cube a timeout
    if level >= cfg['max_level']:
        return out
    ws = wait_slot()
    if ws < 0:
        out['status'] = 'KILLED'
        return out
    write_cnf_with_cube(W['body'], W['hdr'], lits, tmp + '.cnf')
    rc, mw, mc = run_proc([cfg['march'], tmp + '.cnf', '-d', str(cfg['recube_depth']), '-o', tmp + '.icnf'],
                          tmp + '.mlog', cfg['march_time'])
    kids = []
    if os.path.exists(tmp + '.icnf'):
        for line in open(tmp + '.icnf'):
            if line.startswith('a '):
                kids.append([int(t) for t in line.split()[1:-1]])
    mlog = open(tmp + '.mlog').read()
    for e in ('.cnf', '.icnf', '.mlog'):
        if os.path.exists(tmp + e):
            os.remove(tmp + e)
    out['march_s'] = mw
    if rc == 20:                       # lookahead refuted CNF + cube (march prints 's UNSATISFIABLE'); no LRAT
        out['status'] = 'MARCH_UNSAT'
        return out
    kids = [kd for kd in kids if kd]
    if rc == 124 or not kids:
        out['err'] = 'march rc %d, %d cubes' % (rc, len(kids))
        return out
    with open(os.path.join(run, 'children', cid + '.icnf'), 'w') as f:
        for kd in kids:
            f.write('a ' + ' '.join(map(str, lits + kd)) + ' 0\n')
    out['status'] = 'SPLIT'
    out['nchild'] = len(kids)
    return out


# ---------------------------------------------------------------- driver side ---------------------------------
class State:
    def __init__(self, run):
        self.run = run
        self.cfg = json.load(open(os.path.join(run, 'config.json')))
        self.last = {}          # id -> result dict (last line wins)
        self.lits = {}
        self.parent = {}
        self.roots = []
        p = os.path.join(run, 'roots.icnf')
        for n, line in enumerate(open(p)):
            if line.startswith('a '):
                cid = 'c%d' % len(self.roots)
                self.roots.append(cid)
                self.lits[cid] = [int(t) for t in line.split()[1:-1]]
        rp = os.path.join(run, 'results.tsv')
        if os.path.exists(rp):
            for line in open(rp):
                if line.startswith('#') or not line.strip():
                    continue
                t = line.rstrip('\n').split('\t')
                d = dict(zip(COLS, t))
                self.last[d['id']] = d
        for cid, d in list(self.last.items()):
            if d['status'] == 'SPLIT':
                self.load_children(cid)
        self.lp_open = {}       # id -> LP status of an --lp-only pass that did not refute the cube
        lp = os.path.join(run, 'lp_open.tsv')
        if os.path.exists(lp):
            for line in open(lp):
                t = line.split('\t')
                if len(t) >= 3:
                    self.lp_open[t[0]] = t[1]

    def load_children(self, cid):
        p = os.path.join(self.run, 'children', cid + '.icnf')
        n = 0
        for line in open(p):
            if line.startswith('a '):
                k = '%s.%d' % (cid, n)
                self.lits[k] = [int(t) for t in line.split()[1:-1]]
                self.parent[k] = cid
                n += 1
        self.last[cid]['_kids'] = ['%s.%d' % (cid, i) for i in range(n)]

    def level(self, cid):
        return cid.count('.')

    def pending(self):
        """tasks to run: unknown cubes, and TIMEOUT leaves below the level limit (re-cube only)"""
        out = []
        st = list(self.roots)
        while st:
            cid = st.pop()
            d = self.last.get(cid)
            if d is None:
                out.append({'id': cid, 'lits': self.lits[cid], 'level': self.level(cid),
                            'skip_lp': cid in self.lp_open})
            elif d['status'] == 'SPLIT':
                st += d['_kids']
            elif d['status'] in ('TIMEOUT', 'PRIOR_TIMEOUT') and self.level(cid) < self.cfg['max_level']:
                out.append({'id': cid, 'lits': self.lits[cid], 'level': self.level(cid), 'skip_sat': True,
                            'skip_lp': d.get('lp') in ('FEASIBLE', 'OPEN') or cid in self.lp_open})
        return out

    def closed(self, cid):
        d = self.last.get(cid)
        if d is None:
            return False
        if d['status'] == 'SPLIT':
            return all(self.closed(k) for k in d['_kids'])
        return d['status'] in CLOSED

    def summary(self):
        from collections import Counter
        leaves = [d for d in self.last.values() if d['status'] != 'SPLIT']
        cnt = Counter(d['status'] for d in leaves)
        nsplit = sum(1 for d in self.last.values() if d['status'] == 'SPLIT')
        un = [d for d in leaves if d['status'] == 'UNSAT']
        lb = sorted(int(d['lrat_bytes']) for d in un if int(d['lrat_bytes']) >= 0)
        wl = sorted(float(d['wall']) for d in un)
        lpd = [d for d in self.last.values() if d['lp'] not in ('-', '')]
        sx = lambda xs, q: xs[min(len(xs) - 1, int(q * len(xs)))] if xs else None
        roots_closed = sum(1 for r in self.roots if self.closed(r))
        skipped = sum(1 for r in self.roots if self.last.get(r, {}).get('status') == 'SKIP')
        s = {'updated': utc(), 'roots': len(self.roots), 'roots_closed': roots_closed, 'roots_skipped': skipped,
             'leaf_status': dict(cnt), 'split': nsplit, 'pending_tasks': len(self.pending()),
             'unsat': len(un), 'unsat_wall_median': sx(wl, 0.5), 'unsat_wall_max': wl[-1] if wl else None,
             'lrat_median': sx(lb, 0.5), 'lrat_max': lb[-1] if lb else None,
             'lean_ok': sum(1 for d in un if d['lean_ok'] == 'yes'), 'lean_limit': self.cfg['lean_limit'],
             'lp_only_open': len(self.lp_open), 'lp_tried': len(lpd) + len(self.lp_open), 'lp_refuted': cnt.get('LP', 0) + cnt.get('LPX', 0),
             'lp_s_total': round(sum(float(d['lp_s']) for d in lpd), 1),
             'cube_s_total': round(sum(max(0.0, float(d['wall'])) for d in self.last.values()), 1)}
        return s

    def write_readme(self, extra=''):
        s = self.summary()
        c = self.cfg
        json.dump(s, open(os.path.join(self.run, 'summary.json'), 'w'), indent=1)
        me = os.path.abspath(sys.argv[0])
        L = []
        L.append('cube-and-conquer run (tools/lib/sat/cubeconquer/run_cube_conquer.py), README updated %s' % s['updated'])
        L.append('CNF: %s  (copied to input.cnf; sha256 %s; %s vars, %s clauses)' % (c['cnf'], c['cnf_sha256'][:16],
                                                                               c['nvars'], c['nclauses']))
        L.append('LP filter: %s%s' % (c['lp'], (' (map %s, mode %s%s)' % (c['map'], c.get('lp_mode', '?'),
                 ', + area >= %s: LPX = refuted using the STATEMENT area hypothesis, not by the CNF alone' % c['area_min']
                 if c.get('area_min') is not None else '')) if c['lp'] != 'none' else ''))
        L.append('First command: %s' % c['command'])
        L.append('Settings: roots from %s; per-cube cap %ss (cadical-3.1.1 --factor=0%s), timeouts re-cubed by march_cu -d %s up to level %s; '
                 '%s workers at nice %s, ulimit -v %s KB; Lean size mark: LRAT <= %s bytes; LRATs kept if <= %s bytes'
                 % (c['roots_from'], c['cap'], ' --lrat=true' if c['lrat'] else '', c['recube_depth'], c['max_level'],
                    c['workers'], c['nice'], c['mem_kb'], c['lean_limit'], c['keep_lrat_max']))
        L.append('')
        L.append('PROGRESS: roots closed %d / %d (%d skipped)   pending tasks %d   %s'
                 % (s['roots_closed'], s['roots'], s['roots_skipped'], s['pending_tasks'], extra))
        L.append('leaf results: %s ; split (re-cubed) cubes: %d' % (json.dumps(s['leaf_status']), s['split']))
        L.append('UNSAT cubes %d: wall median %s s, max %s s; LRAT median %s B, max %s B; %d under the Lean limit'
                 % (s['unsat'], s['unsat_wall_median'] and round(s['unsat_wall_median'], 1),
                    s['unsat_wall_max'] and round(s['unsat_wall_max'], 1), s['lrat_median'], s['lrat_max'], s['lean_ok']))
        L.append('LP: tried %d cubes, refuted %d (certificates lpcert/<id>.json.gz; recheck: python3 -I %s/filter_cube_lp_rect_cover.py '
                 'input.cnf input.map --universe universe.npz --verify lpcert/<id>.json.gz), %s s total'
                 % (s['lp_tried'], s['lp_refuted'], HERE, s['lp_s_total']))
        if s['lp_only_open']:
            L.append('LP-only pass (--lp-only, no solver): %d cubes LP-open, listed in lp_open.tsv (the next normal run skips their LP)'
                     % s['lp_only_open'])
        L.append('cadical wall total %s s' % s['cube_s_total'])
        L.append('')
        L.append('RESUME: python3 -I %s %s      (same dir, config.json is reused; e.g. add --max-level N to re-cube open'
                 ' TIMEOUT leaves deeper, --workers/--cap/--time-limit to change limits)' % (me, self.run))
        L.append('STOP:   touch %s/STOP   (running cubes are killed and rerun on resume; delete STOP before resuming)' % self.run)
        L.append('STATUS: python3 -I %s status %s' % (me, self.run))
        L.append('')
        L.append('Files: results.tsv (one line per finished cube, last line per id wins; columns %s), children/<id>.icnf '
                 '(sub-cubes of a SPLIT cube, full literal lists), lpcert/, lrat/ (kept small LRATs), sat/ (models), run.log'
                 % ','.join(COLS))
        L.append('Cube ids: c<k> = line k of roots.icnf; c<k>.<m> = m-th march_cu sub-cube of c<k> (literals = parent + new).')
        L.append('A root is closed when it is UNSAT/LP/LPX/MARCH_UNSAT/PRIOR_UNSAT or SPLIT with every child closed.')
        open(os.path.join(self.run, 'README.txt'), 'w').write('\n'.join(L) + '\n')
        return s


def log(run, msg):
    with open(os.path.join(run, 'run.log'), 'a') as f:
        f.write('%s %s\n' % (utc(), msg))


def init_run(run, a, argv):
    os.makedirs(run, exist_ok=True)
    for d in ('lpcert', 'children', 'lrat', 'sat', 'tmp'):
        os.makedirs(os.path.join(run, d), exist_ok=True)
    cfg = dict(DEFAULTS)
    for k in DEFAULTS:
        v = getattr(a, k, None)
        if v is not None:
            cfg[k] = v
    if not cfg['cnf']:
        sys.exit('new run: --cnf is required')
    if cfg['workers'] > 4:
        sys.exit('at most 4 workers (machine rule)')
    cfg['cnf'] = os.path.abspath(cfg['cnf'])
    shutil.copy(cfg['cnf'], os.path.join(run, 'input.cnf'))
    cfg['cnf_sha256'] = hashlib.sha256(open(cfg['cnf'], 'rb').read()).hexdigest()
    for line in open(cfg['cnf']):
        if line.startswith('p cnf'):
            cfg['nvars'], cfg['nclauses'] = map(int, line.split()[2:4])
            break
    if cfg['lp'] == 'rect-cover':
        if not cfg['map']:
            sys.exit('--lp rect-cover needs --map (encode_rect_cover_cnf .map: x/y "k,i" -> var, K, M, ncols)')
        cfg['map'] = os.path.abspath(cfg['map'])
        shutil.copy(cfg['map'], os.path.join(run, 'input.map'))
    if cfg.get('lp_rows'):
        cfg['lp_rows'] = os.path.abspath(cfg['lp_rows'])
    cfg['tag'] = 'cc%08x' % random.getrandbits(32)
    cfg['command'] = ' '.join(argv)
    cfg['created'] = utc()
    if cfg['cubes']:
        shutil.copy(cfg['cubes'], os.path.join(run, 'roots.icnf'))
        cfg['roots_from'] = os.path.abspath(cfg['cubes'])
    else:
        t0 = time.time()
        os.environ['CC_RUN'] = cfg['tag']
        r = subprocess.run([cfg['march'], os.path.join(run, 'input.cnf'), '-d', str(cfg['depth']), '-o',
                            os.path.join(run, 'roots.icnf')], capture_output=True, text=True)
        open(os.path.join(run, 'march_root.log'), 'w').write(r.stdout + r.stderr)
        cfg['roots_from'] = 'march_cu -d %d (%.1f s)' % (cfg['depth'], time.time() - t0)
        if not os.path.exists(os.path.join(run, 'roots.icnf')) or 'a ' not in open(os.path.join(run, 'roots.icnf')).read():
            open(os.path.join(run, 'roots.icnf'), 'w').write('a 0\n')     # no cubes: one root = the whole CNF
    json.dump(cfg, open(os.path.join(run, 'config.json'), 'w'), indent=1)
    # seed results: lines 'k STATUS' (k = root line index; STATUS UNSAT -> PRIOR_UNSAT, TIMEOUT -> PRIOR_TIMEOUT, SKIP)
    with open(os.path.join(run, 'results.tsv'), 'a') as f:
        f.write('#' + '\t'.join(COLS) + '\n')
        if cfg['seed']:
            roots = [l for l in open(os.path.join(run, 'roots.icnf')) if l.startswith('a ')]
            for line in open(cfg['seed']):
                t = line.split()
                if len(t) < 2:
                    continue
                k, stt = int(t[0]), t[1].upper()
                stt = {'UNSAT': 'PRIOR_UNSAT', 'TIMEOUT': 'PRIOR_TIMEOUT', 'SKIP': 'SKIP'}[stt]
                lits = roots[k].split()[1:-1]
                f.write('\t'.join(['c%d' % k, '0', stt, t[2] if len(t) > 2 else '-1', '-1', '-1', '-1', '-', '-', '0',
                                   '0', str(len(lits)), ' '.join(lits)]) + '\n')
    log(run, 'init: %s' % cfg['command'])
    return cfg


def main():
    argv = sys.argv[1:]
    if argv and argv[0] == 'cubecnf':        # cubecnf RUN ID OUT.cnf: the exact CNF + cube units cadical saw
        st = State(argv[1])
        body = ''.join(l for l in open(os.path.join(st.run, 'input.cnf')) if l.strip() and l[0] not in 'cp')
        hdr = [int(t) for t in [l for l in open(os.path.join(st.run, 'input.cnf')) if l.startswith('p cnf')][0].split()[2:4]]
        write_cnf_with_cube(body if body.endswith('\n') else body + '\n', hdr, st.lits[argv[2]], argv[3])
        print('wrote', argv[3], 'cube', argv[2], 'lits', len(st.lits[argv[2]]))
        return
    if argv and argv[0] == 'status':
        st = State(argv[1])
        print(json.dumps(st.write_readme(), indent=1))
        return
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('run')
    ap.add_argument('--cnf')
    ap.add_argument('--map', help='x/y variable map (encode_rect_cover_cnf .map format)')
    ap.add_argument('--lp', choices=['none', 'rect-cover'])
    ap.add_argument('--area-min', type=int, help='LP area row sum |R||C| >= N (statement hypothesis only! tags LPX)')
    ap.add_argument('--lp-rows', help='extra at-least rows JSON for the LP (must be implied by the CNF)')
    ap.add_argument('--lp-time', type=float)
    ap.add_argument('--cubes', help='root cubes .icnf (else march_cu -d DEPTH on the CNF)')
    ap.add_argument('--depth', type=int)
    ap.add_argument('--seed', help="prior results 'k UNSAT|TIMEOUT|SKIP [wall]' per root line k (new run only)")
    ap.add_argument('--cap', type=float, help='per-cube cadical wall cap, s (default 60)')
    ap.add_argument('--probe', type=float, help='short cadical run (s) BEFORE the LP; only cubes it cannot close pay for the LP (default 0 = LP first)')
    ap.add_argument('--recube-depth', type=int, help='march_cu -d for re-cubing a timeout (default 4)')
    ap.add_argument('--max-level', type=int, help='max re-cube levels below a root (default 3)')
    ap.add_argument('--march-time', type=float)
    ap.add_argument('--workers', type=int, help='parallel cubes, <= 4 (default 4)')
    ap.add_argument('--nice', type=int, help='absolute niceness (default 19)')
    ap.add_argument('--mem-kb', type=int)
    ap.add_argument('--lean-limit', type=int, help='LRAT bytes counted as Lean-sized (default 5e6)')
    ap.add_argument('--keep-lrat-max', type=int, help='keep UNSAT LRATs up to this many bytes in lrat/ (default 0)')
    ap.add_argument('--no-lrat', dest='lrat', action='store_false', default=None)
    ap.add_argument('--cadical')
    ap.add_argument('--march')
    ap.add_argument('--time-limit', type=float, help='stop starting new cubes after this many s (this session)')
    ap.add_argument('--max-tasks', type=int, help='stop after this many finished tasks (this session)')
    ap.add_argument('--lp-only', action='store_true', help='this session: LP filter only, no cadical/march_cu (SAT slot busy); '
                    'LP-open cubes go to lp_open.tsv and stay pending')
    a = ap.parse_args(argv)
    run = os.path.abspath(a.run)
    if not os.path.exists(os.path.join(run, 'config.json')):
        cfg = init_run(run, a, sys.argv)
    else:
        cfg = json.load(open(os.path.join(run, 'config.json')))
        for k in ('cap', 'probe', 'recube_depth', 'max_level', 'workers', 'nice', 'mem_kb', 'lean_limit', 'keep_lrat_max',
                  'lp_time', 'march_time', 'cadical', 'march'):
            v = getattr(a, k, None)
            if v is not None:
                cfg[k] = v
        if cfg['workers'] > 4:
            sys.exit('at most 4 workers (machine rule)')
        json.dump(cfg, open(os.path.join(run, 'config.json'), 'w'), indent=1)
        log(run, 'resume: %s' % ' '.join(sys.argv))
    if os.path.exists(os.path.join(run, 'STOP')):
        sys.exit('%s/STOP exists: delete it to resume' % run)
    set_abs_nice(cfg['nice'])
    os.environ['CC_RUN'] = cfg['tag']
    if cfg['lp'] == 'rect-cover' and not os.path.exists(os.path.join(run, 'universe.npz')):
        sys.path.insert(0, HERE)
        from filter_cube_lp_rect_cover import RectCoverLP
        ex = json.load(open(cfg['lp_rows'])) if cfg.get('lp_rows') else None
        L = RectCoverLP(os.path.join(run, 'input.cnf'), os.path.join(run, 'input.map'),
                        os.path.join(run, 'universe.npz'), cfg.get('area_min'), ex, log=lambda m: log(run, m))
        cfg['lp_mode'] = L.mode
        json.dump(cfg, open(os.path.join(run, 'config.json'), 'w'), indent=1)
        del L
    st = State(run)
    heap = [(key(t['id']), t['id'], t) for t in st.pending()]
    if a.lp_only:
        if cfg['lp'] == 'none':
            sys.exit('--lp-only needs an LP filter')
        heap = [(k, c, dict(t, lp_only=True)) for k, c, t in heap if not t.get('skip_lp')]
    heapq.heapify(heap)
    stop = {'now': False, 'drain': False, 'why': ''}

    def on_sig(sig, frm):
        stop['now'] = True
        stop['why'] = 'signal %d' % sig
    signal.signal(signal.SIGTERM, on_sig)
    signal.signal(signal.SIGINT, on_sig)
    t0 = time.time()
    done_n = 0
    sat_found = False
    log(run, 'start: %d pending tasks, %d workers' % (len(heap), cfg['workers']))
    rf = open(os.path.join(run, 'results.tsv'), 'a')
    ex = ProcessPoolExecutor(max_workers=cfg['workers'], mp_context=mp.get_context('fork'),
                             initializer=init_worker, initargs=(run,))
    infl = {}
    last_readme = 0
    try:
        while heap or infl:
            if os.path.exists(os.path.join(run, 'STOP')) and not stop['now']:
                stop['now'] = True
                stop['why'] = 'STOP file'
            if stop['now']:
                break
            if a.time_limit and time.time() - t0 > a.time_limit:
                stop['drain'] = True
                stop['why'] = 'time limit'
            if a.max_tasks and done_n >= a.max_tasks:
                stop['drain'] = True
                stop['why'] = 'max tasks'
            while heap and len(infl) < cfg['workers'] and not stop['drain']:
                _, cid, t = heapq.heappop(heap)
                infl[ex.submit(do_task, t)] = cid
            if not infl:
                break
            dn, _ = wait(list(infl), timeout=5, return_when=FIRST_COMPLETED)
            for fu in dn:
                cid = infl.pop(fu)
                try:
                    r = fu.result()
                except Exception as e:
                    log(run, 'task %s failed: %r' % (cid, e))
                    continue
                if r['status'] == 'KILLED':
                    continue
                if r['status'] == 'LP_OPEN':
                    with open(os.path.join(run, 'lp_open.tsv'), 'a') as f:
                        f.write('%s\t%s\t%.1f\n' % (cid, r['lp'], r['lp_s']))
                    st.lp_open[cid] = r['lp']
                    done_n += 1
                    continue
                row = [r['id'], str(r['level']), r['status'], '%.2f' % r['wall'], '%.2f' % r['cpu'],
                       str(r['conflicts']), str(r['lrat_bytes']), r['lean_ok'], r['lp'], '%.1f' % r['lp_s'],
                       str(r['nchild']), str(len(r['lits'])), ' '.join(map(str, r['lits']))]
                rf.write('\t'.join(row) + '\n')
                rf.flush()
                os.fsync(rf.fileno())
                done_n += 1
                d = dict(zip(COLS, row))
                st.last[cid] = d
                if r.get('yield_s', 0) > 1:
                    log(run, '%s waited %.0f s for a foreign SAT process' % (cid, r['yield_s']))
                if r['status'] == 'SPLIT':
                    st.load_children(cid)
                    for k in st.last[cid]['_kids']:
                        heapq.heappush(heap, (key(k), k, {'id': k, 'lits': st.lits[k], 'level': st.level(k)}))
                if r['status'] == 'SAT':
                    sat_found = True
                    log(run, 'SAT cube %s: model in sat/%s.model' % (cid, cid))
                    if cfg['stop_on_sat']:
                        stop['now'] = True
                        stop['why'] = 'SAT cube found'
                if r['status'] == 'ERR':
                    log(run, '%s ERR %s' % (cid, r.get('err')))
            if time.time() - last_readme > 60:
                st.write_readme('(running since %s)' % utc())
                last_readme = time.time()
    finally:
        if stop['now']:
            for p in our_procs(cfg['tag']):
                try:
                    os.kill(p, signal.SIGKILL)
                except OSError:
                    pass
        ex.shutdown(wait=True, cancel_futures=True)
        rf.close()
        for f in os.listdir(os.path.join(run, 'tmp')):
            os.remove(os.path.join(run, 'tmp', f))
        why = stop['why'] or ('all done' if not heap else '')
        s = st.write_readme('(stopped %s: %s)' % (utc(), why) if why != 'all done' else '(finished %s)' % utc())
        log(run, 'end (%s): %d tasks this session; %s' % (why, done_n, json.dumps(s)))
        print(json.dumps(s, indent=1))
    sys.exit(3 if sat_found else 0)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""cc_auto.py — casecensus driver: complete per-case LP census + certified <= 4-child row cut on complete evidence, for
any statement form an adapter (adapters/<name>.py) recognises (owner-approved build 2026-12-20; python3 -I; never
touches the hub).

  cc_auto.py auto <Main.lean> <outdir> [--adapter NAME|auto] [--id ID12] [--register] [-j N] [--budget S] [--no-compile]
  cc_auto.py census <Main.lean> [--adapter NAME|auto] [--id ID12] [-j N] [--budget S]     (census only, no cut)
  cc_auto.py info <Main.lean> [--adapter NAME|auto]       (which adapter matches, case count, branches)
  cc_auto.py mkmain <id12> <out.lean>                     (Main.lean from the task dir, else kb statement.txt)
Adapters: pbr (cover_exclusion 'P B R'; = coverx_cut), pwindow (∀ P:R, 0∉P → … → ∃ w:W, …); fitsT (ordered T → fits J T,
explicit --adapter fitsT only).  auto = the first adapter whose match() accepts.
Exit / last stdout line (same as coverx_cut): 5 SPLIT READY <outdir>/split … | 3 LOW <case> … refutation CANDIDATE (only
when no hypothesis was dropped) | 4 CENSUS INCOMPLETE n/N … / SPLIT FAILED … / LOW on a relaxed model / CENSUS COMPLETE …
no re-cut | 2 NOT-THIS-SHAPE … (no adapter matches, vacuous statement).
Env: CX_J (max LP processes, 5; also <= 10 - load), CX_BUDGET (census s, 2700), CX_GMAX, CX_MARGIN, CX_RECUT, HOME_AGENT,
CC_KB (census root, default work/kb).
"""
import glob, importlib, json, os, re, shutil, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, HERE + '/adapters'); sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]
import cc_engine as E  # noqa: E402

ADAPTERS = ['pbr', 'pwindow']   # hcase (c9ba form): NO-GO, see README
EXPLICIT = ['fitsT']   # only with --adapter NAME (not in auto: keeps the live casecensus:auto route unchanged)


def unit_id(main, given=None):
    if given:
        return given[:12]
    if os.environ.get('AG25_ID'):
        return os.environ['AG25_ID'][:12]
    m = re.findall(r'[0-9a-f]{12,}', os.path.abspath(main))
    return m[-1][:12] if m else 'unknown00000'


def load(name):
    return importlib.import_module(name)


def match(main, name='auto', **kw):
    """(adapter name, Problem) or raise NotShape with every adapter's reason"""
    why = []
    for n in (ADAPTERS if name in (None, 'auto') else [name]):
        try:
            return n, load(n).Problem(main, **kw)
        except E.NotShape as e:
            why.append(f'{n}: {e}')
        except Exception as e:   # an adapter bug must not crash the route: report it as not-this-shape
            why.append(f'{n}: adapter error {type(e).__name__}: {e}')
    raise E.NotShape('; '.join(why))


def main_auto(a, cut=True):
    main = os.path.abspath(a.main)
    tid = unit_id(main, a.id)
    try:
        an, pb = match(main, a.adapter)
    except E.NotShape as e:
        print(f'NOT-THIS-SHAPE {e}'); return 2
    cdir = f'{E.KBROOT}/{pb.family}/{tid}/census'
    os.makedirs(cdir, exist_ok=True)
    E.LOGF[0] = cdir + '/census.log'
    E.log(f'== {tid} {pb.name} [{an}]: {pb.head()}; dropped {pb.dropped}')
    cen = E.Census(pb, cdir)
    d0, n = cen.status()
    J, la = E.j_procs(a.j)
    if a.j:
        os.environ['CX_J'] = str(min(a.j, int(os.environ.get('CX_J', 5))))
    E.log(f'{n} cases x {cen.nb} branches; {d0} already closed (cache); load {la:.1f} -> {J} processes')
    t = time.time()
    st = E.run_census(cen, a.budget, J)
    d, n = cen.status()
    E.log(f'census {st}: {d}/{n} cases closed in {time.time() - t:.0f} s')
    open(cdir + '/progress.txt', 'w').write(f'{time.strftime("%FT%TZ", time.gmtime())} {d}/{n} cases certified '
                                            f'({pb.case_desc()}, {cen.nb} branches, adapter {an}); state {st}\n')
    if isinstance(st, tuple):
        fi, o, v = st[1]
        rel = ('no hypothesis dropped: the LP is exact for this case, so it is a refutation CANDIDATE (exact search on '
               'it next)') if not pb.dropped else f'the LP relaxes the dropped hypotheses {pb.dropped}'
        print(f'LOW {pb.low_txt(fi, o, v)}; {d}/{n} cases certified; {rel}')
        return 4 if pb.dropped else 3
    if st != 'done':
        print(f'CENSUS INCOMPLETE {d}/{n} cases certified, open: {open_structure(pb, cen)} (cache {cdir}; rerun resumes)')
        return 4
    if not cut:
        print(f'CENSUS COMPLETE {n}/{n} cases certified ({cdir})'); return 0
    rb = pb.recut_block() if hasattr(pb, 'recut_block') else None
    if rb:
        print(f'CENSUS COMPLETE {n}/{n} cases certified but {rb}: no re-cut (CX_RECUT=1 allows it); evidence {cdir}')
        return 4
    os.makedirs(a.outdir, exist_ok=True)
    res, err = E.write_split(main, tid, pb, cen, a.outdir, an, compile_=not a.no_compile)
    if err:
        print(f'SPLIT FAILED {err} (census complete {n}/{n}, {cdir})'); return 4
    sd = os.path.join(a.outdir, 'split')
    row = f'{tid}\t{sd}/split.json\t{E.home_agent(main, tid)}\tpython3 -I {sd}/ev.py\t{tid} {pb.row_note(res, n)}\n'
    open(sd + '/retake_row.tsv', 'w').write(row)
    reg = E.register(row, tid) if a.register else False
    print(f'SPLIT READY {sd} ({res["children"]} children by {pb.cut_var()} rows {res["chain"]}, sizes {res["sizes"]}; '
          f'{n}/{n} cases x {cen.nb} branches closed [{an}]; compile user {res.get("user")} s, {res["bytes"]} bytes; '
          f'evidence complete; retake row {"registered" if reg else sd + "/retake_row.tsv"})')
    return 5


def open_structure(pb, cen):
    from collections import Counter
    c = Counter()
    for o in cen.opts:
        if not all(o in cl for cl in cen.closed):
            rows = sorted(pb.case_rows(o))
            c[rows[0] if rows else -1] += 1
    return ', '.join(f'row {r}: {k}' for r, k in sorted(c.items())) or 'none'


def mkmain(tid, out):
    tid = tid[:12]
    for p in glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/agents/*/tasks/pnp/{tid}*/Main.lean') + glob.glob(f'{os.environ.get("OG_HOME", "/nonexistent")}/tasks/pnp/{tid}*/Main.lean'):
        shutil.copy(p, out); return p
    st = glob.glob(f'{E.OG}/work/kb/*/{tid}/statement.txt')
    if not st:
        raise SystemExit(f'no task dir and no kb statement for {tid}')
    d = os.path.dirname(st[0])
    name = 'OG.S' + tid + '0' * 20
    try:
        name = json.load(open(d + '/pack.json'))['write']['theorem'] or name
    except Exception:
        pass
    open(out, 'w').write(f'import Mathlib\n\ntheorem {name} : {open(st[0]).read().rstrip()} := by\n  sorry\n')
    return f'{st[0]} ({name})'


def main_info(a):
    try:
        an, pb = match(os.path.abspath(a.main), a.adapter)
    except E.NotShape as e:
        print(f'NOT-THIS-SHAPE {e}'); return 2
    print(json.dumps({'adapter': an, 'name': pb.name, 'family': pb.family, 'cases': len(pb.cases), 'head': pb.head(),
                      'branches': [pb.branch_txt(b) for b in range(len(pb.branches))], 'dropped': pb.dropped,
                      'key': pb.key}, indent=1, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['auto', 'census', 'info', 'mkmain'])
    ap.add_argument('main')
    ap.add_argument('outdir', nargs='?')
    ap.add_argument('--adapter', default='auto')
    ap.add_argument('--id')
    ap.add_argument('-j', type=int)
    ap.add_argument('--budget', type=float, default=float(os.environ.get('CX_BUDGET', 2700)))
    ap.add_argument('--no-compile', action='store_true')
    ap.add_argument('--register', action='store_true')
    a = ap.parse_args()
    if a.cmd == 'mkmain':
        print(mkmain(a.main, a.outdir)); sys.exit(0)
    if a.cmd == 'info':
        sys.exit(main_info(a))
    if a.cmd == 'auto' and not a.outdir:
        ap.error('auto needs <outdir>')
    sys.exit(main_auto(a, cut=a.cmd == 'auto'))

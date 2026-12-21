"""run_family.py BOARD.json FAMILY_PREFIX OUTDIR [--jobs 2]  (python3 -I)
Runs gen.py (no compile) on every cached statement (work/kb/_stmts) of the family's open rows and writes
OUTDIR/results.tsv: id, exit code, status line.  Read-only on the hub cache."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
KB = os.environ.get('STMTS', 'stmts')


def one(i, outdir):
    d = os.path.join(outdir, i)
    os.makedirs(d, exist_ok=True)
    main = os.path.join(d, 'Main.lean')
    with open(main, 'w') as f:
        f.write('import Mathlib\n\ntheorem OG.unit : ' + open(os.path.join(KB, i + '.txt')).read() + ' := by\n  sorry\n')
    t0 = time.time()
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'gen.py'), main, os.path.join(d, 'Proof.lean'),
                        '--work', d, '--timeout', '600'], capture_output=True, text=True)
    last = [l for l in r.stdout.splitlines() if l.strip()]
    for fn in os.listdir(d):          # keep the directory small: CNFs are regenerated on demand
        if fn.endswith('.cnf') or fn.endswith('.lrat'):
            os.remove(os.path.join(d, fn))
    return i, r.returncode, round(time.time() - t0), (last[-1] if last else r.stderr[-200:]).replace('\t', ' ')


def main():
    a = sys.argv[1:]
    jobs = 2
    if '--jobs' in a:
        k = a.index('--jobs'); jobs = int(a[k + 1]); del a[k:k + 2]
    board, fam, outdir = a
    d = json.load(open(board))
    ids = [t['id'][:12] for t in d['tasks'] if t.get('family', '').startswith(fam)]
    ids = [i for i in ids if os.path.exists(os.path.join(KB, i + '.txt'))]
    os.makedirs(outdir, exist_ok=True)
    with ThreadPoolExecutor(jobs) as ex, open(os.path.join(outdir, 'results.tsv'), 'a') as out:
        for i, rc, dt, line in ex.map(lambda i: one(i, outdir), ids):
            out.write(f'{i}\t{rc}\t{dt}\t{line}\n'); out.flush()
            print(i, rc, dt, line, flush=True)


if __name__ == '__main__':
    main()

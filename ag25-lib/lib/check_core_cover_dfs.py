#!/usr/bin/env python3
# tool: decide with a compiled exact DFS (check_core_cover_dfs.c) whether a cell set F (--verify F.json) of an AG25 rectangle-cover instance is covered by <= K zero rectangles (distinct maximal traces of the closed blocks on F); fast replacement for cover_dfs in search_hard_core_subset.py
# in: --verify F.json --k 12 --max-cols 11 --avoid-cols a,b --excl R:C|R:cols (repeatable) --time 3600 --memmb 1500   out: one line 'VERIFY cover found <traces>' | 'VERIFY no K-cover of F (|F|=n, t traces, N nodes)' | 'VERIFY undecided after S s (N nodes)'; exit 0 cover, 1 none, 2 undecided; compiles the .c (next to this file) into the current directory
# by: w6-subagent 2026-12-21 (for 70f0a92330f0)
"""python3 -I; stdlib only. The C file must sit next to this script (copy both)."""
import argparse, json, os, subprocess, sys, tempfile


def zf(i, j):
    return ((i + j // 5 * (5 - i // 5)) if j < 25 else i // 5) % 5 != j % 5


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--avoid-cols', default='')
    ap.add_argument('--avoid-rows', default='', help='drop closed blocks containing any of these rows (w6 2026-12-21)')
    ap.add_argument('--max-cols', type=int, default=30)
    ap.add_argument('--excl', action='append', default=[])
    ap.add_argument('--excl-f', action='append', default=[])
    ap.add_argument('--k', type=int, default=11)
    ap.add_argument('--time', type=float, default=3600)
    ap.add_argument('--memmb', type=float, default=1500)
    ap.add_argument('--verify', required=True)
    a = ap.parse_args()
    Z = [[zf(i, j) for j in range(30)] for i in range(25)]
    avoid = {int(x) for x in a.avoid_cols.split(',') if x}
    C = [c for c in range(30) if c not in avoid]
    rows_of = lambda S: {i for i in range(25) if all(Z[i][j] for j in S)}
    excl = set()
    for e in a.excl:
        R, Cs = e.split(':')
        R = {int(x) for x in R.split(',')}
        Cs = {j for j in range(30) if all(Z[i][j] for i in R)} if Cs == 'cols' else {int(x) for x in Cs.split(',')}
        excl |= {(i, j) for i in R for j in Cs}
    for s in a.excl_f:
        S = {int(x) for x in s.split(',')}
        excl |= {(i, j) for i in rows_of(S) for j in S}
    cells = [tuple(c) for c in json.load(open(a.verify))['cells']]
    tgt = {(i, j) for i in range(25) for j in C if Z[i][j] and (i, j) not in excl}
    for c in cells:
        if c not in tgt:
            sys.exit(f'cell {c} of F is not a target cell')
    n = len(cells)
    if n > 512:
        sys.exit('|F| > 512')
    fi = {c: k for k, c in enumerate(cells)}
    rowm = [0] * 25
    colm = {c: 0 for c in C}
    for k, (i, j) in enumerate(cells):
        rowm[i] |= 1 << k
        colm[j] |= 1 << k
    cz = {c: sum(1 << i for i in range(25) if Z[i][c]) for c in C}
    full = (1 << 25) - 1
    seen = {full}
    fr = [full]
    while fr:
        nf = []
        for R in fr:
            for c in C:
                R2 = R & cz[c]
                if R2 and R2 not in seen:
                    seen.add(R2)
                    nf.append(R2)
        fr = nf
    traces = set()
    for R in seen:
        Cs = [c for c in C if cz[c] & R == R]
        if not Cs or len(Cs) > a.max_cols or any(R >> int(x) & 1 for x in a.avoid_rows.split(',') if x):
            continue
        rs = 0
        for i in range(25):
            if R >> i & 1:
                rs |= rowm[i]
        cs = 0
        for c in Cs:
            cs |= colm[c]
        b = rs & cs
        if b:
            traces.add(b)
    tl = sorted(traces, key=lambda t: -bin(t).count('1'))
    mx = []
    byc = [[] for _ in range(n)]
    for t in tl:
        cs = [k for k in range(n) if t >> k & 1]
        c0 = min(cs, key=lambda k: len(byc[k]))
        if not any(t & m == t for m in byc[c0]):
            mx.append(t)
            for k in cs:
                byc[k].append(t)
    here = os.getcwd()
    wide = n > 256
    exe = os.path.join(here, 'check_core_cover_dfs_w8' if wide else 'check_core_cover_dfs')
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_core_cover_dfs.c')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.check_call(['gcc', '-O2', '-march=native'] + (['-DW=8'] if wide else []) + ['-o', exe, src])
    fd, path = tempfile.mkstemp(suffix='.tr', dir=here)
    with os.fdopen(fd, 'w') as f:
        f.write(f'{n} {a.k} {len(mx)}\n')
        for t in mx:
            idx = [k for k in range(n) if t >> k & 1]
            f.write(str(len(idx)) + ' ' + ' '.join(map(str, idx)) + '\n')
    try:
        p = subprocess.run([exe, path, '--time', str(a.time), '--memmb', str(a.memmb)], stdout=subprocess.PIPE, text=True, stderr=None)
    finally:
        os.unlink(path)
    lines = p.stdout.strip().split('\n')
    h = lines[0].split()
    if h[:2] == ['RESULT', 'cover']:
        trs = [[list(cells[int(x)]) for x in l.split()] for l in lines[1:] if l.strip()]
        print(f'VERIFY cover found {json.dumps(trs)}')
        sys.exit(0)
    if h[:2] == ['RESULT', 'none']:
        print(f'VERIFY no {a.k}-cover of F (|F|={n}, {len(mx)} traces, {h[2]} nodes)')
        sys.exit(1)
    if h[:2] == ['RESULT', 'undecided']:
        print(f'VERIFY undecided after {h[3]} s ({h[2]} nodes)')
        sys.exit(2)
    sys.exit(f'driver error: {p.stdout}')


if __name__ == '__main__':
    main()

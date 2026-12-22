#!/usr/bin/env python3
# tool: branch cubes for a rectangle-cover CNF: every closed row set R of one rectangle slot k (R = rows of cols(R), cols(R) = zero columns common to R) with given size, pin cells inside the box (rows in R, cols in cols(R)), required / forbidden rows -> one cube per option over all x[k,*] literals (.icnf 'a' lines)
# in: MAP (encode_rect_cover_cnf .map) OUT.icnf --slot K --size 4 | --size-max 2 | --size-ne 3 [--pin i,j ...] [--req i ...] [--forbid i ...] [--max-options N]   out: OUT.icnf, prints 'options N'; exit 2 if > --max-options (nothing written)
# by: linux cubeauto build 2026-12-21 (generalises w5/u0ee1/mkr1.py + w2 eeb9 cubes.py: R1 = closed 4-row sets through (12,12), 969 cubes)
"""python3 -I; stdlib only, self-contained (no imports from other lib files).

Order of the options (and so of the cube lines) = itertools.combinations over the non-required rows, the same order
as mkr1.py, so for --size 4 --pin 12,12 the file equals w5's r1_15_19.icnf / w2's r1_4_21.icnf line by line.
Soundness: in a closed-style CNF (encode_rect_cover_cnf style closed + nonempty) slot k's rows are always a closed
nonempty row set; if its size / pins / row conditions are forced by the CNF, the cubes cover every model, so
CNF UNSAT <=> every cube UNSAT. The caller must only pass conditions the CNF itself forces.
Library use: options(M, ncols, size=..., pins=..., req=..., forbid=...) -> list of sorted row lists."""
import sys, json, itertools, argparse


def zero(M, i, j):
    return not (M[i] >> j) & 1


def cols_of(M, ncols, R):
    return [j for j in range(ncols) if all(zero(M, i, j) for i in R)]


def rows_of(M, ncols, C):
    return [i for i in range(len(M)) if all(zero(M, i, j) for j in C)]


def options(M, ncols, size=None, size_max=None, size_ne=None, pins=(), req=(), forbid=(), size_min=1):
    """closed nonempty row sets R (cols(R) nonempty) with the given size condition, pin cells inside R x cols(R)"""
    R0 = sorted(set(req) | {i for i, _ in pins})
    rest = [i for i in range(len(M)) if i not in R0 and i not in set(forbid)]
    sizes = [size] if size is not None else list(range(max(size_min, len(R0), 1), (size_max or len(M)) + 1))
    if size_ne is not None:
        sizes = [s for s in sizes if s != size_ne]
    out = []
    for s in sizes:
        if s < len(R0):
            continue
        for T in itertools.combinations(rest, s - len(R0)):
            R = sorted(R0 + list(T))
            C = cols_of(M, ncols, R)
            if not C or any(j not in C for _, j in pins):
                continue
            if rows_of(M, ncols, C) == R:
                out.append(R)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('map')
    ap.add_argument('out')
    ap.add_argument('--slot', type=int, required=True)
    ap.add_argument('--size', type=int)
    ap.add_argument('--size-max', type=int)
    ap.add_argument('--size-ne', type=int)
    ap.add_argument('--pin', action='append', default=[], help='i,j (repeatable)')
    ap.add_argument('--req', action='append', type=int, default=[])
    ap.add_argument('--forbid', action='append', type=int, default=[])
    ap.add_argument('--max-options', type=int, default=20000)
    a = ap.parse_args()
    mp = json.load(open(a.map))
    M, C = mp['M'], mp['ncols']
    pins = [tuple(int(t) for t in p.split(',')) for p in a.pin]
    opts = options(M, C, a.size, a.size_max, a.size_ne, pins, a.req, a.forbid)
    print('options', len(opts))
    if len(opts) > a.max_options:
        sys.exit(2)
    x = mp['x']
    with open(a.out, 'w') as f:
        f.write('p inccnf\n')
        for R in opts:
            f.write('a ' + ' '.join(str(x['%d,%d' % (a.slot, i)] if i in R else -x['%d,%d' % (a.slot, i)])
                                    for i in range(len(M))) + ' 0\n')


if __name__ == '__main__':
    main()

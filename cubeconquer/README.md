# cubeconquer: checkpointed cube-and-conquer with an LP filter for rectangle-cover CNFs

For an UNSAT-expected CNF that a single SAT run cannot finish (for example "K all-zero rectangles cover the zero
cells" of the AG25 table, the 25 x 30 non-incidence table of the affine plane of order 5): split the CNF into cubes
(march_cu), drop the cubes an LP already refutes (with a re-checkable certificate), give each remaining cube a short
CaDiCaL run with LRAT, and re-cube the cubes that time out deeper. Every finished cube is written to disk at once, so
a stopped run resumes where it stopped.

## Command

    python3 -I run_cube_conquer.py RUN --cnf f.cnf --map f.cnf.map --lp rect-cover --depth 10 --cap 60 \
            --recube-depth 4 --max-level 3 --workers 4 --time-limit 7200
    python3 -I run_cube_conquer.py RUN                      # resume (RUN/config.json is reused)
    python3 -I run_cube_conquer.py RUN --max-level 5        # resume and re-cube open TIMEOUT leaves deeper
    python3 -I run_cube_conquer.py status RUN               # progress, rewrites RUN/README.txt
    touch RUN/STOP                                          # stop cleanly (remove it before resuming)
    python3 -I run_cube_conquer.py cubecnf RUN c12.3 x.cnf  # the exact CNF + cube units of one cube

Without `--map` / `--lp` it is plain cube-and-conquer for any CNF. Main options: `--cubes F.icnf` (roots from an
existing march_cu run), `--seed FILE` (import earlier per-root verdicts), `--cap` (CaDiCaL wall cap per cube, 60 s),
`--recube-depth` (4), `--max-level` (3), `--keep-lrat-max` (keep LRAT files up to this size), `--no-lrat`,
`--time-limit`, `--max-tasks`, `--lp-time` (30 s per cube), `--probe S` (short CaDiCaL run before the LP),
`--lp-only` (LP pass only). Built-in limits: at most 4 workers, nice 19, 4 GB address space per solver, and it waits
while another SAT process (cadical, kissat, march_cu, ...) that it did not start is running.

Binaries: `cadical-3.1.1` and `march_cu` in `CC_TOOLS` (default: `bin/` next to the script).

## Results (RUN/results.tsv, one line per finished cube)
`LP` (refuted by the LP filter, certificate in RUN/lpcert/<id>.json.gz), `UNSAT` (CaDiCaL, LRAT size logged; small
LRATs kept with `--keep-lrat-max`), `SAT` (model in RUN/sat/, the run stops: the CNF is satisfiable), `TIMEOUT`,
`SPLIT` (re-cubed; children in RUN/children/<id>.icnf), `MARCH_UNSAT`. A root is closed when it is UNSAT / LP / LPX /
MARCH_UNSAT or SPLIT with every child closed.

## The LP filter (`--lp rect-cover`, `filter_cube_lp_rect_cover.py`)
For CNFs of "K rectangles cover the cells" with a JSON map (`x` {"k,i": var}, `y` {"k,j": var}, `K`, `M` row masks,
`ncols`). Per cube: unit propagation; each slot must pick a Galois-closed zero block that agrees with the fixed
literals; LP rows from the remaining clauses; column generation over all blocks (scipy HiGHS). Infeasible gives an
integer Farkas vector that `filter_cube_lp_rect_cover.py --verify CERT` rechecks from scratch. It is a relaxation of
the CNF, so an LP-refuted cube is UNSAT for the CNF. `--area-min N` adds an area row (only when the statement has
such a hypothesis; those cubes are tagged `LPX`).

## Lean
A closed cube's LRAT becomes a kernel-checked Lean file with the `rup` tool (published next to this one):
`cubecnf RUN ID x.cnf`, then `python3 -I emit.py x.cnf RUN/lrat/ID.lrat x.lean --trim-cnf --renumber`
(Lean v4.36.0, Mathlib, `decide +kernel` only). The LRAT size limit flag (`--lean-limit`, 5 MB) marks the cubes whose
Lean file fits a normal compile (about 90 s at 5 MB).

Needs Python 3 with numpy and scipy.

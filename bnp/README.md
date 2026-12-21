# bnp: branch-and-price over enumerated columns (cover LPs), checkpointed best-first tree

`bnp_core.py` is a generic library for "min c.x subject to rlo <= A x <= rhi" where every column is enumerated in A
(for example all maximal all-zero blocks of the AG25 table, the 25 x 30 non-incidence table of the affine plane of
order 5). It keeps one HiGHS simplex master warm across nodes, prices all columns at once (rc = c - A^T y), and gives
a Lagrangian node bound that is valid before the column generation converges.

## Library (`bnp_core.py`)
- `Problem`: the model (A, c, row bounds, column bounds).
- `BnP`: warm master, full vectorised pricing, global cut rows, per-node branch rows / bounds / exclusions,
  Lagrangian bound `y.b + sum_{rc>0} rc*lo + kappa*min(0, min rc)` (valid when kappa >= sum x).
- `choose_branch`: `var` (most fractional column), `pair` (Ryan-Foster style for covers: child 1 excludes every
  column covering both cells, child 2 adds sum_{columns covering both} x >= 1), `group` (a driver-defined column
  group sum, children <= floor / >= ceil).
- `Tree`: best-first search, prunes when bound > target - 1 for an integer objective, checkpoint every 25 nodes.
- `knuth_dives`: random root-to-leaf dives, Knuth's tree-size estimate.

## Drivers (an AG25 AREA54 cover model: 339,180 maximal blocks with at most 9 columns)
- `lib/f1_build.py`: builds the model file `c89c_model.npz` (block incidence, cell rows).
- `run_bnp_c89c.py --model c89c_model.npz --out DIR --mode root|tree|knuth`: `root` = LP + rounds of
  Chvatal-Gomory cuts (saved to cuts.npz), `tree` = branch-and-price (resumes from DIR/state.json), `knuth` = dives.
- `solve_confdw_c89c.py --model c89c_model.npz --out DIR`: a stronger configuration Dantzig-Wolfe relaxation (one
  column per set of seven 6x9 blocks), heuristic pricing plus a periodic exact HiGHS MIP whose dual bound is a valid
  Lagrangian lower bound; `--fix` / `--ban` give the branching for a branch-and-price on this master.

Outputs: `nodes.jsonl` (one line per node: status, lp, lb, branch, global bound), `hist.jsonl`, `state.json` +
`pool.npy` (resume), `dives.jsonl`. Memory: model + transposes about 1.5 GB; each cut row about 70k nonzeros.

## Lean
No Lean output: this computes lower bounds for "prove bound >= target" claims. A bound found this way is turned
into a Lean proof by a separate certificate route (for example a certified split by the branching variable).

Needs Python 3 with numpy, scipy and highspy (HiGHS 1.16.1, `pip install highspy`).

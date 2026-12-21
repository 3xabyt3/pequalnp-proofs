# ag25-rounding: max-margin integer certificate tables from LP duals (AG25 closure proofs)

Many AG25 proofs (25 x 30 non-incidence table of the affine plane of order 5) need an INTEGER cell table w with
- `∀ closed V, Σ_{i ∈ V, j ∈ cols V} w_ij ≤ CAP` (checked in Lean by a closure DFS), and
- for every case c served by the table: `obj_c · w ≥ rhs_c`.
An LP gives a fractional w; plain flooring often loses the margin. This tool finds integer tables with the largest
worst-case margin.

## Files
- `round.py`: the tool (CLI + importable `round_table(...)`, `Problem.from_arrays`).
- `verify.py`: independent exact checker (own block loads from the 360,905 maximal blocks, exact integer case sums,
  optional DFS node-count simulation).
- `adapt.py`: problem builders for two statement shapes (reserve pieces; residual-478 pieces from per-case LP files).
- `INTEGRATION.md`: how the generators call it.

## Method (per table)
1. LP: max t subject to `obj_c·w − rhs_c ≥ t` for the cases of the group, block rows by cutting planes (HiGHS).
2. Floor + greedy repair, and greedy raising of the worst case's best cells.
3. MILP (scipy `milp`, HiGHS): max t over integer w in the box `[floor(y)−r, ceil(y)+r] ∩ [lb, ub]` with rows =
   exactly the blocks whose maximal load in the box exceeds CAP (so every MILP point is feasible for all blocks).
4. The best integer table is re-checked exactly (`verify.py`).

## Command

    python3 -I adapt.py residual478 <dir with lp/<k>.json> prob.json
    python3 -I round.py prob.json --out OUTDIR --mode cover --tau 40 [--radius 2] [--jobs N]
    python3 -I verify.py prob.json OUTDIR [--dfs]

## Lean
No Lean output; the tables feed the closure-DFS generators (Lean v4.36.0, Mathlib, `decide +kernel`).

Needs Python 3 with numpy and scipy; `lib/ag25.py` provides the table and the maximal blocks.

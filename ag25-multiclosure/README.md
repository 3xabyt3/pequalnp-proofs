# ag25-multiclosure: "K tables x all closed sets" in one Lean file (K up to ~300)

Proves, for K explicit integer tables `T k` on the 25 x 30 AG25 table (non-incidence table of the affine plane of
order 5) and caps `cap k`,

    ∀ V closed (plain / rel18 / forced rows out), ∀ k < K, ∑ i ∈ V, ∑ j ∈ cols V, T k i j ≤ cap k

in ONE pruned row DFS checked by the kernel (`decide +kernel`, Mathlib only). Results (namespace NAME):
`NAME.closure_le`, `NAME.closure_sum`, `NAME.closure_sum_real`, `NAME.closed_plain` / `closed_sub` / `closed_rel`;
tables are defined from packed rows (`AG25V.TV PR c NK`), so the header costs 25 guard ANDs instead of 750·K table
lookups.

## Commands

    python3 -I mc_gen.py (--weights W0.json,W1.json,... | --wlist LIST.txt) (--cap N | --caps N0,...) \
        --out OUT.lean --ns NAME [--variant plain|rel18|forced:a,b] [--limit N] [--tail glue.lean] \
        [--order r0,...] [--cbits C] [--async] [--simonly] [--stats] [--stub]
    python3 -I mcw_gen.py ... --window LO..HI        # caps proved only for closed V with LO <= cell count <= HI

`W.json` maps `"i,j"` to a nonnegative integer. `--wlist` = one W.json path per line. `--simonly` prints the DFS node
count only (compile time ≈ 20 s + 0.6 ms x nodes); `--stats` the mean number of live tables per node; `--stub`
writes `sorry` leaves (glue test only). Leaves are checked one at a time (`set_option Elab.async false`) to bound
memory; `--async` turns that off.

## Files
- `mc_gen.py`, `mcw_gen.py`: generators. `MultiV.lean` (namespace AG25V), `MultiW.lean` (window variant): generic
  parts. `lib/`: the closure DFS and its soundness proof (`ClosureF.lean`, `multi_ClosureF.lean`, and the older
  `Closure.lean`, `multi_Closure.lean`), copied unchanged into every output.
- `glue_e70e.py`: example glue for a residual-cost piece.

## Measured
Kernel time per DFS node is flat in K (about 0.6 ms); node counts grow slowly with K (313k nodes at K = 1, 503k at
K = 106 on one instance). Memory: about 8.5 GB with leaves checked one at a time.

## Lean
Lean v4.36.0, `import Mathlib`, `decide +kernel` only; axioms [propext, Classical.choice, Quot.sound]. Compile with
`lake env lean OUT.lean` inside a Lake project with Mathlib (12 GB memory budget for large K).

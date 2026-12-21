# ag25-qwindow: many-table closure proofs with a LOAD window (AG25QW)

Proves, for K integer tables `T k` with caps `cap k` and one more window table `Wq` with cap `QCAP`, on the 25 x 30
AG25 table (non-incidence table of the affine plane of order 5):

    NAME.closure_le_q : ∀ V, closedA m A V → (∀ i ∈ F, i ∉ V) → load m Wq V ≤ QCAP →
                        ∀ k < NK, load m (T k) V ≤ cap k

i.e. closed sets whose Wq-load exceeds QCAP may exceed the caps. Kernel only (`decide +kernel`), axioms
[propext, Classical.choice, Quot.sound]. Same packing / header as `ag25-multiclosure` (AG25V).

## Command

    python3 -I mcq_gen.py (--weights W0.json,... | --wlist LIST.txt | --wpack ALL.json) (--cap N | --caps N0,...) \
        --qweights Q.json --qcap N --out OUT.lean [--ns NAME] [--variant plain|rel18|forced:a,b|out:a,b] \
        [--limit N] [--tail glue.lean] [--order r0,...] [--cbits C] [--stub] [--simonly] [--stats]

`W.json` / `Q.json` map `"i,j"` to a nonnegative integer. `--simonly` = numpy simulation of the DFS (node count,
leaves with q ≤ / > QCAP). Variants (A = closure rows, F = rows out of V): `plain` (A = all, F = ∅); `forced:a,b` /
`rel18` (F out of V, closure only for the other rows); `out:a,b` (V closed in the full sense and a, b ∉ V).
Extra results: `closure_sum_q`, and when Wq is 0/1: `qcells`, `closure_le_qc` (the window as a cell count).

## Files
- `mcq_gen.py`; `MultiQW.lean` / `MultiQWF.lean` (namespace AG25QW: `dfsQW`, `sel_test`, `leafQ`, `mainQW`,
  `rootQW`); `lib/`: `ClosureF.lean`, `multi_ClosureF.lean`, `MultiV.lean` (copied verbatim into each output),
  `ag25.py`; `test/`: smoke tests (`mk_tables.py` needs a folder of example tables: `S128`).

## Lean
Lean v4.36.0, `import Mathlib`. Compile with `lake env lean OUT.lean` inside a Lake project with Mathlib.

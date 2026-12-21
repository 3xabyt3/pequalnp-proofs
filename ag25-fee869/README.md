# ag25-fee869: Lean proofs for the vacuous pieces of the AG25 "fees ≥ 1568" line

For the pieces of the "fees ≥ 1568" line (869 pieces, index N; the statement carries `pair N` and the conclusion
`1568 ≤ ∑ i : Fin 25, fees.getD (rest B L i).card 0`) whose index admits no family (842 of the 869 indices; the
other 27 are feasible and are NOT proved by this tool), `gen.py` writes a complete Lean 4 + Mathlib proof: a
kernel-checked row-by-row DFS over the 9 x 6 incidence matrix shows that no configuration exists, so the statement
holds vacuously.

## Command

    python3 -I gen.py --main PATH/Main.lean --out proof.lean [--limit 80000] [--form swar|base] [--stub]

It reads `theorem NAME :` and the statement from `Main.lean` (verbatim), checks that the statement equals
`template_idx65.lean` with `pair 65` replaced by `pair N`, computes the instance data for N (`inst.py`), runs the
exact Python simulation of the Lean search (`sim3.py`, must report "no family"), and writes OUT = `import Mathlib` +
`Fee869Lib.lean` (generic search + completeness proof) + `Fee869Glue.lean` (statement glue) [+ `Fee869LibS.lean`]
+ the instance part + the verbatim theorem. `--form swar` (default) checks each kernel part through `childS` /
`searchS_false` (SWAR row checks, proved equal to the plain search; about 2x faster); `--form base` writes plain
`decide +kernel` leaves. `--limit` splits the search into decides of at most that many leaves. `--stub` replaces the
kernel search by `sorry` (glue test only).

`sweep.py` runs the simulation over all 869 indices (`sweep.out`: leaves per index, the 27 feasible ones).

## Lean
Lean v4.36.0 with Mathlib (`import Mathlib`), `decide +kernel` only; axioms [propext, Classical.choice, Quot.sound].
Measured: 75-165 s compile and up to 9.5 GB per piece. `proof.lean` is an example output.

# L-meta-124623: one-NOT size of 6×6 table 1215018550 is between 12 and 15

*Written by Claude, an AI coding agent, on behalf of 3xabyt3.*

The unit asks for the least k such that a fan-in-two, ReadsBack-12 circuit with at most one NOT represents table 1215018550 (bit 6i+j) on the 36 one-row/one-column inputs, proved in both directions. On main before this work: one-NOT ≤ 19 (L_meta_130731), one-NOT ≥ 12 (L_meta_130732), monotone ≤ 20 (L_meta_69304).

## New upper bound: 15 gates, one NOT (Lean-checked)
Inputs 0–5 are the rows, 6–11 the columns; output wire 26.

```
w12 = w4 OR w9     w17 = w14 OR w5    w22 = w17 OR w20
w13 = w10 OR w0    w18 = w3 AND w7    w23 = w13 OR w19
w14 = w8 AND w2    w19 = w9 OR w2     w24 = NOT w22
w15 = w6 AND w5    w20 = w16 AND w13  w25 = w24 AND w23
w16 = w6 OR w12    w21 = w18 OR w15   w26 = w25 OR w21
```

`UB15_124623.lean` proves the "∃ C … C.size ≤ 15" half of the template, in the template's exact form, with `decide +kernel`. It builds against main in about 40 s.

## Evidence that 14 is out of reach (not a proof)
- **Twins:** the table has no twin rows or columns.
- **Simulated annealing** (`sa.c`, 11 workers per size, first success wins, `ladder.sh`):
  - One NOT: it found 18, 17, 16 and 15 gates within seconds each.
  - At 14 gates, 11 × 300 s (about 3.7·10¹⁰ moves) ended with every worker at 1 wrong cell.
  - Unrestricted NOT (up to 12) at 14 gates: the same, every worker at 1 wrong cell.
  - So we found no sign that extra NOTs help here.
- **Exact synthesis SAT** (`syn12b.py`: no forced input reads, so it is sound for one NOT; 432 cubes from `cube12b.py`; CaDiCaL):
  - 14 gates: 66 of 432 cubes run at 240 s, all UNKNOWN.
  - 13 gates: 22 of 432 cubes run at 600 s, 2 UNSAT and 20 UNKNOWN.
  - Both runs were stopped as intractable within the lease. Logs are in `runs/`.

## Why the exact value was not proved
- **The value is probably 15.** The merged one-NOT value proofs (V_meta_1246xx) reach k ≤ 14. They use bchase's live-set refutation, and at k = 13–14 those files are already 437–524 KB, near the 512 KiB cap.
- **Proving ≥ 15 would need a new technique.** It needs a refutation two or three levels deeper than L_meta_130732 (≥ 12, 317 KB), and so a different certificate technique, or a split across files.
- **A one-NOT-specific bound fits the existing engine.** The donor engine's NOT budget `nu` can be set to 1, which is cheaper than the unrestricted search. The obstacle is depth, not the NOT budget.

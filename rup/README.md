# rup: kernel-checked RUP / LRAT certificates on Nat bitmasks

Turns a CaDiCaL UNSAT answer into a Lean theorem checked by the kernel only (`decide +kernel`; no `native_decide`,
`bv_decide`, `ofReduceBool` or `sorry`). `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

## Workflow

    cadical -q --lrat=true --no-binary X.cnf X.lrat          # exit 20 = UNSAT
    python3 -I emit.py X.cnf X.lrat OUT.lean --trim-cnf --renumber [--glue-def F.lean --glue-term T]
    lib/lean_compile.sh OUT.lean                             # lake env lean OUT.lean inside LEAN_PROJECT

The theorem is about the CNF stored in the file (`cl T B F i`); with `--glue-def` / `--glue-term` it is about a Lean
clause generator (the kernel checks that the two agree): `glue/php.lean` is a demo (`phpCnf 6 5`).

## Files
- `RupLib.lean`: checker + full soundness proof (no sorry), inlined into every generated file: `unsat_of_check`,
  `unsat_of_check_gen`, `go_join` / `check_of` (piecewise kernel checks).
- `emit.py`: DIMACS + LRAT -> Lean file. Trims unused lemmas, re-runs the proof in a Python mirror of the Lean checker
  first, splits the check into pieces of at most 1000 steps.
- `gen_php.py`: pigeonhole CNFs for calibration; `run1.sh`: compile with timing; `test/`: earlier library versions.

## Design
Clause = (positive variables, negative variables), each list packed into one Nat; hints packed the same way; all
clauses in one Braun tree. A RUP step starts from the assignment falsifying the clause and, for each hint, computes
the not-yet-false literals with GMP Nat operations (empty = conflict, one bit = unit, else fail). Soundness is about
250 lines (`prop_sound`, `rup_sound`, `go_sound`, `unsat_of_check`).

## Cost (Lean v4.36.0, Mathlib; about 6.7 GB of the memory is the Mathlib import)
About 50-85 µs per hint literal (0.18-0.25 ms per hint). PHP(8,7) (410k hint literals): 27 s; a 1.13 M-literal
rectangle-cover case: 85 s, 7.7 GB; 5.6 M literals: 521 s, 9.1 GB. Practical limit for a 900 s judge: about 7.5 M
hint literals, i.e. CaDiCaL proofs of a few seconds. Keep pieces <= 1000 steps (kernel deep recursion); never emit
big `List Nat` literals.

Needs Python 3 and CaDiCaL.

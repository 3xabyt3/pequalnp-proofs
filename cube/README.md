# cube: Boolean-cube CSP certificates (eight-coordinate `Q := F s + F sᶜ` pieces)

For the Boolean-cube integer-function pieces of the form `Q := F s + F sᶜ` (functions on subsets of an
eight-element set with mod-3 conditions, row sums and `N = 12`): statement -> CSP (`fq2.py`, `csp2.py`) -> CNF ->
CaDiCaL `--lrat` -> the `rup` emitter (published next to this folder) + `CubeLib.lean` (clause validity) +
`FQGlue.lean` (facts from the hypotheses) -> one Lean file checked by the kernel only (`decide +kernel`; axioms
propext / Classical.choice / Quot.sound).

## Command

    python3 -I gen.py MAIN OUT [--work DIR] [--timeout S] [--stats-only]
    python3 -I gen.py --demo hex|tri OUT        # end-to-end test on an explicit pattern

Exit codes: 0 proof file written to OUT; 2 not this template; 3 SAT on the encoding (a counterexample candidate,
check it against the full statement); 4 UNSAT but the proof is too big for one file (> 7.5 M hint literals) or the
solver budget ran out (split by case and rerun on the pieces; for the A-structure units this writes `OUT.split/`
with a certified split); 5 a hypothesis the encoding needs has no Lean glue yet.

## Canonical S6 route (`S6Lib.lean`, `s6.py`)
- `S6.core_map`: the hypotheses are invariant under relabelling by S6 on {2..7}; `S6.inv_extra`: same for row sums
  and `N = 12`.
- `S6.canonB` (kernel decide over 2^15 graphs): every 2-regular graph on {2..7} is a hexagon or two triangles after
  one of 70 relabellings.
- `S6.reduce`: the unit follows from 4 canonical cases `S6.CaseStmt u0 P A G` (A in {0,1}, G hexagon/triangles);
  each case is a pinned cube instance of 0.9-1.2 M hint literals.
- `s6.py split` writes the whole-unit split (S6 glue + one case proved in the file + 3 children); `s6.py child`
  proves a canonical child in one file (about 615 s compile). Other commands: `s6.py stats|glue|case|full`.

`run_family.py` runs the generator over a folder of statements (`STMTS`, default `stmts/`).

## Lean
Lean v4.36.0 with Mathlib (`import Mathlib`). Generated files are 4-5 MB; compile with a 12 GB memory budget
(`lake env lean FILE` inside a Lake project with Mathlib; about 550-620 s per canonical case).

Needs Python 3 and CaDiCaL on PATH.

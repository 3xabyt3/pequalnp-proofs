# ag25-coverx-cut: complete branch census and certified row cut for AG25 cover-exclusion pieces

For the AG25 "cover exclusion" pieces (the 25 x 30 non-incidence table of the affine plane of order 5, table list
starting `34636833`), statements of the form

    let M : List ℕ := [34636833, ...]; ...; let P := fun (B : Finset (Fin 25)) (R : Fin 12 → Finset (Fin 25)) => ...
    ¬ ∃ B R, (R 1).card = 4 ∧ 7 ≤ (R 0).card ∧ (∃ t, R t ∈ F) ∧ P B R

(and the fixed-B forms `¬ ∃ R : Fin 12 → Finset (Fin 25), ...` / `∀ R, ... → False`), the root cover LP is usually
just below the slot count, so one LP proves nothing. This tool:

1. parses the statement (`cx_parse.py`): fixed blocks, pinned cells, slot conditions, degree-3 rows and columns;
   conjuncts it does not know are dropped (the LP is then a relaxation, still sound) and listed in `plan.txt`;
2. picks the constrained slot with the fewest options (maximal all-zero rectangles allowed in it) and runs, for
   every option group, the residual cover LP over all 360,905 maximal rectangles (`cx_lp.py`, scipy HiGHS, dual by
   constraint generation). Every stored dual vector is a certificate: its bound is re-checked against ALL blocks;
3. when every option of every branch has a certificate with bound > K, writes a certified split with at most 4
   children (a by-cases chain over three rows of the branch slot), with the Lean glue, and an evidence checker
   `ev.py` (`cx_ev.py`) that rebuilds the children and re-checks every certificate.

The children are not proved; each child statement carries the same complete census (its options are a subset).

## Command

    AG25_ID=<id12> python3 -I cx_auto.py auto <Main.lean> <outdir> [-j N] [--budget S] [--slot T]
    python3 -I cx_auto.py info <Main.lean>              # parse only: option count per slot, branch slot
    AG25_ID=<id12> python3 -I cx_auto.py census <Main.lean>   # census only, no cut
    python3 -I <outdir>/split/ev.py                    # evidence check, exit 0 = complete

Input: the task's `Main.lean` (the statement exactly as the task gives it). The census is resumable: certificates
are cached under `$PNP_WORK/work/kb/cover_exclusion/<id12>/census/` (`PNP_WORK` defaults to `./pnp_work`).

Exit codes (last stdout line):
- 5 `SPLIT READY <outdir>/split (...)`: `split.json`, `Split.lean`, `SplitAx.lean` (with `#print axioms`),
  `kids.lean` (children elaborate alone with sorry), `child<k>/Main.lean`, `cut.json`, `plan.txt`, `ev.py`.
- 3 `LOW option ...`: an option the LP cannot close on a statement with no dropped conjunct (a refutation candidate).
- 4 `CENSUS INCOMPLETE ...` (budget; rerun resumes) or `SPLIT FAILED ...`.
- 2 `NOT-THIS-SHAPE ...`.

Environment: `CX_J` (parallel LP processes, default 5), `CX_BUDGET` (census seconds, 2700), `CX_GMAX` (first group
size, 16), `CX_MARGIN` (0.05), `CX_METHOD` (`highs-ipm`), `OG_HOME` (your OpenGoat home directory, to find
`pack.json` / `split-rules.txt` of the task by id; otherwise the folder of `Main.lean` is used), `LEAN_CHECK` /
`LEAN_PROJECT` (compile step, below).

## Lean

Lean v4.36.0 with Mathlib; every generated file starts with `import Mathlib`. The glue uses only `by_cases`,
`rintro`, `exact` (no census in Lean: the by-cases chain partitions every R, the census is the evidence).
The compile check calls `lib/lean_check.sh FILE` (runs `lake env lean FILE` inside `LEAN_PROJECT`, a Lake project
with Mathlib, and prints one PASS/FAIL line); set `LEAN_CHECK` to use your own command.

## Files
- `cx_auto.py` (driver), `cx_parse.py` (statement parser), `cx_lp.py` (LP model and certificates), `cx_ev.py`
  (evidence checker copied into each split).
- `lib/ag25.py`: the AG(2,5) table, the 360,905 maximal blocks (cached in `lib/data/blocks.bin`, rebuilt in a few
  seconds if missing), collineations.
- `lib/taskrules.py`: split depth, character and fan-out limits read from the task folder.

Needs Python 3 with numpy and scipy (HiGHS). Measured: about 17-20 s per group LP; a unit with 969 options closed
in about 36 minutes on one LP process.

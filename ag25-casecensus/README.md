# ag25-casecensus: general case-census cut engine for AG25 pieces (with statement adapters)

Many AG25 pieces (the 25 x 30 non-incidence table of the affine plane of order 5, table list starting `34636833`)
quantify over a finite case variable where every case has its own LP certificate but no single table covers all
cases. This engine enumerates every case, finds and caches one exact certificate per case (or per group of cases),
and, when the census is complete, writes a certified split with at most 4 children (a by-cases chain over the row
membership of the case variable) plus an evidence checker `ev.py`. It generalises `ag25-coverx-cut`; an ADAPTER
supplies the statement form.

## Adapters (`adapters/<name>.py`)
- `pbr`: cover-exclusion `¬ ∃ B R, ... ∧ P B R` and the fixed-B forms `¬ ∃ R : Fin 12 → Finset (Fin 25), ...` /
  `∀ R, ... → False` (case = option of the branch slot; certificate = residual cover LP dual, re-checked exactly).
- `pwindow`: window pieces `∀ P : R, 0 ∉ P → <hyps> → ∃ w : W, (supp) ∧ g w P + T < Σ w ∧ ∀ Q : R, 0 ∉ Q →
  g a Q ≤ g a P → g w Q ≤ c` (case = P in the window; witness table per case, exact integer check).
- `fitsT` (explicit `--adapter fitsT` only): `... ∀ (T : List (Finset (Fin 30))) (C : Finset (Fin 30)), ordered T →
  fits J T → C ∈ T → ... → False` (case = closed block C).

## Command

    python3 -I cc_auto.py info <Main.lean> [--adapter NAME|auto]       # adapter, case count, branches
    AG25_ID=<id12> python3 -I cc_auto.py auto <Main.lean> <outdir> [--adapter NAME|auto] [-j N] [--budget S] [--no-compile]
    AG25_ID=<id12> python3 -I cc_auto.py census <Main.lean> [--adapter NAME]   # census only, exit 0 when complete
    python3 -I <outdir>/split/ev.py                                    # evidence check, exit 0 = complete

Input: the task's `Main.lean`. The census is resumable; certificates are cached under
`$PNP_WORK/work/kb/<family>/<id12>/census/` (`PNP_WORK` defaults to `./pnp_work`; `CC_KB=<dir>` moves it).

Exit codes (last stdout line):
- 5 `SPLIT READY <outdir>/split (...)`: `split.json`, `Split.lean`, `SplitAx.lean` (`#print axioms`), `kids.lean`
  (children elaborate alone with sorry), `child<k>/Main.lean`, `cut.json`, `plan.txt`, `ev.py`.
- 3 `LOW <case>: exact LP ... <= K ...; refutation CANDIDATE` (only when no hypothesis was dropped).
- 4 `CENSUS INCOMPLETE ...` (budget; rerun resumes) / `SPLIT FAILED ...`.
- 2 `NOT-THIS-SHAPE <adapter>: <reason>`.

Environment: `CX_J` (parallel LP processes, 5), `CX_BUDGET` (census seconds, 2700), `CX_GMAX`, `CX_MARGIN`,
`CX_METHOD` (`highs-ipm`), `OG_HOME` (your OpenGoat home directory, to read the task's `pack.json` /
`split-rules.txt` by id; otherwise the folder of `Main.lean` is used), `LEAN_CHECK` / `LEAN_PROJECT`.

## Lean

Lean v4.36.0 with Mathlib; generated files start with `import Mathlib`. The glue is a `by_cases` chain with
`rintro` / `exact` (no census in Lean; the census is the evidence for the cut). The compile check calls
`lib/lean_check.sh FILE` (runs `lake env lean FILE` in `LEAN_PROJECT`, a Lake project with Mathlib, and prints one
PASS/FAIL line); set `LEAN_CHECK` to use your own command.

## Files
- `cc_auto.py` (CLI), `cc_engine.py` (sharded census, certificate cache, cut search, split writer), `cc_ev.py`
  (evidence checker), `cc_box.py`, `hcase_area_lp.py`, `adapters/`.
- `lib/`: the cover-exclusion parser / LP model / glue reused by the `pbr` adapter (`cx_auto.py`, `cx_lp.py`,
  `cx_parse.py`, `cx_ev.py`, also published as `ag25-coverx-cut`), `ag25.py` (table, 360,905 maximal blocks,
  collineations), `taskrules.py`, `lean_check.sh`.

Needs Python 3 with numpy and scipy (HiGHS).

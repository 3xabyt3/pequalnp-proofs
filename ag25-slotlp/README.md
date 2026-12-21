# ag25-slotlp: slot / cover LP library for AG25 cover pieces (screening, not a certificate)

`lib/slotlp.py` is the LP model behind most "K rectangles cannot cover the table" pieces of the AG25 family (the
25 x 30 non-incidence table of the affine plane of order 5, table list starting `34636833`): fixed blocks
(`a`, `box B`, ...) plus K slots; a slot `k` below the number of pins holds a block through pin `s k` (optionally
with a class: row count / area); the other slots are free. Columns = (slot group, maximal block) pairs over the
360,905 maximal all-zero blocks; rows: every residual zero covered >= 1, every row point / column >= its degree minus
the fixed blocks, block-count rows (#area >= m in [lo, hi], #6x9 blocks), optional far-pair rows. Objective: min
free weight; the piece is refuted (as an LP relaxation) iff the LP value exceeds the number of free slots. Solved by
column generation (scipy HiGHS); branches are bound changes on one slot group, warm-started from the root pool.

The cover LP (`cover` mode, closure statements with `let D` / `closed b`): max sum y over D with every closed box
loading <= 1.

## Command

    python3 -I lib/slotlp.py spec   <Main.lean>                  # the parsed spec as JSON (edit it, pass the .json)
    python3 -I lib/slotlp.py root   <Main.lean|spec.json> [--relax]
    python3 -I lib/slotlp.py table  <Main.lean|spec.json> --branch-on SLOT [--limit N] [--exact] [--out TSV]
    python3 -I lib/slotlp.py refute <Main.lean|spec.json> --branch-on SLOT [--k K] [--out TSV]
    python3 -I lib/slotlp.py cover  <Main.lean>

Input: the task's `Main.lean` (statement with the AG25 table) or a spec JSON. LP values are floats: use the tool to
see which branch variable separates the cases and where the LP is above the slot count; the proof itself needs an
exact certificate (for example the `ag25-coverx-cut` or `ag25-casecensus` census, which re-check every dual
exactly). Root column pools are cached in `$PNP_WORK/work/kb/slotlp_cache` (`PNP_WORK` defaults to `./pnp_work`).

## Lean
No Lean output. The statements it reads are the Lean v4.36.0 / Mathlib task statements (`import Mathlib`).

## Files
- `lib/slotlp.py`: the library and CLI. `lib/ag25.py`: the table, the 360,905 maximal blocks (cached in
  `lib/data/blocks.bin`, rebuilt in a few seconds when missing), collineations.

Needs Python 3 with numpy and scipy.

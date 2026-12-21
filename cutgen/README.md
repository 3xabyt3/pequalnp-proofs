# cutgen: certified case-cut emitter for screen-layout units

Writes the usual case cut of a screen-layout statement as an OpenGoat split: children = the parent statement with a
case conjunct `P` / `¬(P)` inserted after the `∃` binder tuple (optionally restricted to words of length <= L), glue =
`intro ...; dsimp only ...; rintro ⟨binders, hyps⟩; by_cases ...; exact hI ⟨...⟩` with the binder tuple threaded
automatically. It never contacts the hub.

## Commands

    python3 cutgen.py suggest <task>                       # usual predicates for this statement + usual --maxlen
    python3 cutgen.py emit <task> --case 'P' [--case 'P2' ...] [--maxlen L] [--check] [--out DIR]
    python3 cutgen.py check <dir> [--alone]                # rules + offline compile -> PASS/FAIL table
    python3 cutgen.py repro split_<id> [--check]           # regenerate a past cut from its parent and compare
    python3 cutgen.py mine                                 # rebuild mined.tsv (predicates used in your split_*/ folders)

`<task>` = a task folder, its `Main.lean` / `split.json`, a `split_*` folder, or a task id (looked up under
`$OG_HOME/tasks/pnp` and `$OG_HOME/agents/*/tasks/pnp`; `OG_HOME` = your OpenGoat home directory). The parent
statement, header and the split theorem name come from the task's `split.json` (fallback `Main.lean`). Output
(default `split_<id12>/` under `PNP_WORK`, default the current directory): `split.json` (`{og_split: 1, children,
lean}`), `Split.lean`, `Children.lean` (`theorem childK : (...) := sorry`, for the elaborate-alone check).
`suggest` needs `mined.tsv` (build it with `mine` from your own past split folders).

## Options (emit)
- `--case P` (repeatable): 1 case -> 2 children; 2 cases: `--mode grid` (4 children) or `--mode chain` (3 children).
  At most 4 children.
- `--neg 0:'Q'`: explicit negative case (glue uses `push_neg`).
- `--maxlen L` (or one per child): only words of length <= L; tightens an existing bound or hoists an inner one.
- `--at K`: insert the case before conjunct K. `--extra C:'STMT'[::'PROOF']`: extra conjunct for child C.
- `--glue dsimp|intro`; `--check`: compile Split.lean and Children.lean; `--alone`: each child in its own file.

## Checks (PASS/FAIL table)
2..4 distinct children different from the parent; task depth <= 7; each child <= 2000 characters outside the
leading lets; no `match` / `by` / comments / string literals in children; Split.lean compiles without sorry; children
elaborate. With `--check`, children are also gated by the `screenwit` tool (`SCREENWIT` = path of screenwit.py):
a child with a witness in the bounded box is reported FALSE.

## Shapes handled
- `lets; ¬ ∃ binders, c1 ∧ ... ∧ ∀ w : List L, ...` (most screen units).
- `lets; ∀ binders, H1 → ... → concl` (the case becomes the first hypothesis).
- `lets; ¬ NAME arg` with `let NAME := fun (p : T) => ∃ binders, body` (children state the unfolded form).

`repro/` holds regenerated past cuts used as regression tests (`repro <dir> --check`).

## Lean
Lean v4.36.0 with Mathlib (`import Mathlib`); the glue uses `by_cases`, `rintro`, `exact`, `push_neg`. Compiles run
`lib/lean_compile.sh FILE` (`lake env lean FILE` inside `LEAN_PROJECT`, a Lake project with Mathlib; or set
`LEAN_COMPILE`).

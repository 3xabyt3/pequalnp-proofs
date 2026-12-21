# screenwit: exact small-integer witness finder and child-truth gate for screen-layout statements

For the "screen layout" statements (3 x 3 readers built by `fit` with rank-r updates, letters `Option (Fin 3) × Bool`,
a score per colour, conditions on all words up to a length with at most one blank): statement (Lean text) -> spec ->
CNF over small two's-complement integers -> CaDiCaL -> decode -> exact integer check -> for bounded statements a
kernel-only Lean refutation `¬ (statement)`. UNSAT is never a proof (it only covers a bounded box); it is used as a
gate: a split child that has a witness in the box is FALSE and must not be handed in.

## Commands

    python3 -I screenwit.py parse  SRC                                   # what the encoder sees
    python3 -I screenwit.py find   SRC --cores 3 --timeout 600 --out DIR --compile   # FOUND -> witness.json + Refute.lean
    python3 -I screenwit.py find   SRC --ladder --timeout 3600 --out DIR --compile   # words <= 3 via the <= 2 relaxation
    python3 -I screenwit.py lns    SRC START.json --timeout 900 --out DIR --compile  # exact LNS from an annealer point
    python3 -I screenwit.py gate   SRC --cores 3 --timeout 600           # exit 0 PASS (UNSAT in box), 1 FALSE CHILD, 2 UNDECIDED
    python3 -I screenwit.py gatesplit SPLITDIR --cores 3 --timeout 600   # gate every child of a split.json
    python3 -I screenwit.py check  SRC WITNESS.json                      # exact bounded check + all-lengths closure
    python3 -I screenwit.py lean   SRC WITNESS.json OUT.lean --compile   # Lean refutation for a known witness

`SRC` = a `.lean` file (theorem/example), a task `pack.json`, a raw statement, `split.json#k` (child k), or
`id:<hex prefix>` (looked up under `$OG_HOME/agents/*/tasks/pnp`, `split_*/task.lean`, `work/**/`). `--cores K`
splits ONE instance into cubes on the sign bits of three score entries.

Main options: `--bits B` entry box [-2^(B-1), 2^(B-1)-1] (default 2), `--hbits`, `--sbits`, `--W W` score modulus 2^W
(default 12; 8 is a good trade-off), `--Wacc`, `--primes 3,5,7` (extra mod-p channels), `--core L` (length cap for
statements without one, default 3), `--vals lo,hi`, `--nogauge`, `--init L` (first word length of the lazy CEGAR).

## Statements handled
`fit` with `(r p : I → ℕ)` or `(p s : I → Bool)`, `run` (foldl), `out` (two products P/Q) or `score (C c)` / an inline
full 3 x 3 bilinear sum, right reader forward or reversed, word hypotheses `≤ 1 blank`, `w.length ≤ L`, and the usual
extra conjuncts (`x i = 0`, `A (none,false) = 0`, det conditions, rank minors). Anything else: `Unsupported: <reason>`.

## How it works
Parameters are B-bit vectors; letter matrices and run states are computed exactly with bound tracking; scores modulo
2^W plus optional one-hot mod-p channels (rejection forces 0 in every channel, acceptance needs a nonzero channel).
CEGAR over word lengths; every SAT model is decoded and checked EXACTLY (and, when possible, repaired by an exact
score annihilator); FOUND is reported only for an exactly checked witness.

## Lean
`Refute.lean`: Lean v4.36.0, `import Mathlib`, a kernel-only (`decide +kernel`) proof of `¬ (statement)` for bounded
statements, with `#print axioms`. `--compile` runs `lib/lean_compile.sh FILE` (`lake env lean FILE` inside
`LEAN_PROJECT`, a Lake project with Mathlib; or set `LEAN_COMPILE`).

Needs Python 3, sympy, and CaDiCaL on PATH (`cadical`). `check` also uses the `screen99` tool when the statement is in
its family (`SCREEN99` = path of its `search.py`; default `../screen99/search.py`).

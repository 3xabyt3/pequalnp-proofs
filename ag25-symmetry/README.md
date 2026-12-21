# ag25-symmetry: orbit reduction of AG25 case lists (Python + Lean transport lemmas)

Table convention: `z i j` iff bit j of `M[i]` is 0 (point i off line j) for the 25 x 30 non-incidence table of the
affine plane of order 5 (table list starting `34636833`).

## Group facts (`ag25sym.py`, exhaustive search, not assumed)
- Table automorphisms (row permutation s, column permutation t with z(s i, t j) iff z(i, j)): 12,000, all
  re-checked, closed under products, transitive on points and lines (= AGL(2,5); t is determined by s). Cached in
  `data/aut.json` (the search takes about 3 minutes the first time).
- Stabiliser sizes: points {0},{1} fixed: 20; point 0: 480; the set A = {0,1,5,6,13,23}: 12; A + point 0: 2.

## Python
    python3 -I ag25sym.py                       # group facts
    python3 -I gen_reduce.py SPEC.json OUT.lean [--ns NS] [--lib] [--min-factor 1.5]
Library: `automorphisms()`, `act(g, obj)` on row / column / cell masks, tuples (ordered), frozensets (unordered
families), weights; `stabiliser(fixed)`; `orbit_reduce(cases, H)` gives the representatives and, for every case, an
element g with g.case = rep; `orbit_count`.

Strict vs relaxed: keep in the stabiliser only the data the per-case obligation uses. Pins that only restrict the
case variable select which cases exist and can be dropped from the obligation; data the certificate uses (fixed
rectangles, masks, forbidden rows, weights in the conclusion) must be preserved.

## Lean (`Sym.lean`, namespace AG25Sym, Mathlib only; paste it into the proof file)
- `Aut M` (s, t, hz); `Aut.ofLists M s si t ti (by decide +kernel)`; `Aut.id/trans/symm`.
- `cols/rows/closed/rect/hit/maskCells` (definitionally equal to the task statements' lets).
- Transport lemmas: `cols_act rows_act zcols_act closed_act rect_act sum_rect_act hit_act card_act mem_act
  card_filter_act maskCells_act fam_closed_act fam_cover_act sum_sdiff_rect_act load_act` and `cost_inv`.
- `reduce`: `∀ w ∈ WIT, P w.1` from `∀ c ∈ REPS, P c`, one map index per case, checked by decide.

`gen_reduce.py` SPEC = `{"cases": [[rows],...], "fixed": [{"row":i},{"col":j},{"cell":[i,j]},{"rows":[..]},
{"cols":[..]},{"rect":[..]},{"mask":[N0..N24]},{"wmask":[[..],..]}]}`. It writes the maps (each checked by decide),
`Pres a` (the fixed data), REPS, WIT and `cases_of_reps P hinv hr : ∀ w ∈ WIT, P w.1`. Exit 2 when the reduction
factor is below `--min-factor`.

## Recipe
1. Census as usual (case list in Python; Lean census glue `A ∈ WIT.map Prod.fst`).
2. Decide what the per-case certificate needs; write `fixed` for exactly that data; run gen_reduce.py.
3. One certificate per representative with your usual generator.
4. `hinv : ∀ a, Pres a → ∀ c, P (actR a c) → P c` from the transport lemmas.

Demos (`demo/`): `ddbae_reduce.lean` (a 14-cover exclusion reduced to 2 obligations by 69 maps, compiles in about
34 s), `ddbae_strict_reduce.lean` (220 cases -> 13 representatives, 20 s), `e70e_glue_test.lean`.
`units.py` re-measures orbit counts for a few units from their case lists (set `SCRATCH` to the folder holding them).

Lean v4.36.0, Mathlib, `decide +kernel` only; axioms [propext, Classical.choice, Quot.sound].

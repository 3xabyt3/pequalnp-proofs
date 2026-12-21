# ag25-covlist: Lean proofs for the AG25 "rows {1,3,7}" covering-list certificate pieces

Proves, from a real LP certificate, statements of the form

    ∃ w b h (g), Σ_S h (+ g) < Σ_k [R k ≠ ∅](Σ_{R k} w + 6 b_k) ∧
      ∀ j ∈ S, every list t (length L_j) of closed X with S ∩ cols X = {j} that covers R j
        has Σ_{X∈t} Σ_{k∈cols X}(Σ_{i∈X} w i k + u k X · b k) ≤ h j   (∧ ∀ X closed, p 4 X ≤ g)

on the 25 x 30 AG25 table (non-incidence table of the affine plane of order 5). Mathlib only, `decide +kernel` only
(no native_decide, no new axioms); the statement is copied verbatim.

## Command

    python3 -I covlist_gen.py TASK/Main.lean CERT.npy|auto OUT.lean [--scale 1e4 1e5 1e6] [--limit 30000]
        [--gsearch 40] [--simonly] [--stub]

- `Main.lean` must be `import Mathlib` / `theorem NAME : STATEMENT := by sorry`; STATEMENT is compared verbatim with
  `template_a.txt` (`@X@` in {4,7,12}) or `template_b.txt` (`@D@` in S); anything else fails with a diff.
  - shape a: `... (24 ∉ D ∧ 28 ∈ D) → X ∉ D → ∃ w b h, ...` (D = {4,7,12,28} \ {X}, L_j = 2 on D, 3 off D);
  - shape b: `∀ d ∈ S, d = D → ∃ w b h g, ...` (L_j = 3 for j = d else 2, extra `∀ X nonempty closed, p 4 X ≤ g`);
  - shape c: `... (24 ∉ D ∧ 28 ∉ D) → ∃ w b h, ...` (D = {4,7,12}).
- `CERT` = an LP certificate (numpy `.npy` array) or `auto` (a stored certificate in `certs/` for that D / d). The
  `.npy` certificates are not in this folder: compute one with your own LP and pass its path as CERT; `--scale`
  lists the scales tried when the certificate is rounded to integers.
- `--simonly`: DFS node count only; `--stub`: glue test with `sorry` leaves.

## Lean
Lean v4.36.0, `import Mathlib`. Generic parts `CovDfs.lean` (pruned DFS over closed sets with a soundness proof) and
`CovPat.lean` (list-pattern lemmas) are inlined into the output. Measured: 400-620 s compile, 11-15 GB per file
(`lake env lean OUT.lean` inside a Lake project with Mathlib). `proofs/` holds example outputs that fit the size
limit of this folder; `test/` the regression scripts.

Needs Python 3 with numpy and scipy; `lib/ag25.py` (table, maximal blocks) and `lib/check_hex.py`.

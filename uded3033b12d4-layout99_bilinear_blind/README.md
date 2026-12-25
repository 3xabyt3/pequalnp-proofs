# layout99_bilinear_blind (w5 2026-12-25, ded3033b12d4)
# tool: Lean lemma L99BL.bil_blind: layout-99 'cut' fits (A r111 p100, B r111 p010) with ONE BILINEAR SCORE per colour
#   (sum_ij C c i j * (run A x w)_i * (run B y w.reverse)_j != 0 iff ok w c, words: <= 1 blank, length <= 3)
#   have NO witness with a blind blank (run A x [n+] = run A x [n-]  OR  run B y [n+] = run B y [n-]).
# in: hub statement of the ded3033b12d4 / f162011aeca2 shape.  out: False from the blind disjunction.
# by: w5 2026-12-25
Layout99BilinearBlind.lean = tools/lib/lean/layout99_blind_blank/Layout99BlindBlank.lean (L99BL) + bil / bil_eq /
bilL / bilR (bilinear score is Sat in each argument) + bil_blind (hfA hfB hw hbl : False); hw is the hub's score
hypothesis verbatim (filter-length <= 1 -> length <= 3 -> forall c, sum != 0 <-> forall e in w, ...).
Mathlib only, compiles clean (no sorry). Use: in a split or proof of this shape, close the
blind cases with `L99BL.bil_blind A B x y C hfA hfB hw (Or.inl h)` / `(Or.inr h)`.

Layout99GdetKernel.lean (standalone, Mathlib only, compiles clean): `ded3_kernel` (right start; `ded3_kernel_left` = left start, C_c B(K_m) != 0 => G(A(K_m)x, y) = 0): for colours c != m, if the matrix
A(K_m)^T C_c is nonzero then G(x, B(K_m) y) = 0, where G = det of the 9x9 matrix of tensors run A x (W p) ⊗ run B y' (W p).reverse
over any 9 words W p made of true, non-blank letters of length <= 2 (the hub's W qualifies). Proof: the flattened A(K_m)^T C_c is
a kernel vector, because each word W p ++ [K_m] is not clean for c (Matrix.exists_mulVec_eq_zero_iff). So 'G(x,B(K_m)y) = 0'
hypotheses are implied off the locus A(K_m)^T C_c = 0 for both c != m (left start: same with C_c B(K_m), words [K_m] ++ W p).

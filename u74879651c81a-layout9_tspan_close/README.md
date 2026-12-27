# layout9_tspan_close (w2 2026-12-27, 79dbd0324a20)

Opposite layout 9 tensor-span pieces (A fit r=p=(2,1,1), B fit r=p=(0,1,1), X1 || X2, Y dependent pairwise
non-parallel; conclusion `∃ c w, test w ∧ ok c w ∧ v w ∈ hull (¬ ok c)`). B colour 0 has rank 0, so B(K0) = B(f) and
v[K0] = X0⊗Y0, v[f] = (A(f)x)⊗Y0 share Y0. Abstract closing identities (Mathlib only, compiles in ~5 s, no sorry):

- `W2L9C.close_c1 S ...`: X0⊗Y0, n⊗Y0, X2⊗Y2 ∈ S; a X1 = b X2 (a ≠ 0); g0 Y0 + g1 Y1 + g2 Y2 = 0 (g1 ≠ 0);
  k X1 = s X0 + t n (k ≠ 0)  ⇒  X1⊗Y1 ∈ S.  (colour 1 with w = [K1]; colour 2 symmetric)
- `W2L9C.close_c0 S ...`: X1⊗Y1, X2⊗Y2, n⊗Y0 ∈ S; a X1 = b X2 (a ≠ 0); g0 ≠ 0; k X0 = s X1 + t n  ⇒  X0⊗Y0 ∈ S.

`tens a b = fun p => ((a p.1 * b p.2 : ℤ) : ℚ)` is the screen's `v w` with U w = a, W w = b.
Consequence: a counterexample has X0, X1, n = A(f)x a basis of Q^3 (det(X0,X1,n) = 0 gives one of the two spans
once X0, X1 are non-parallel and n != 0). - L9NonBasis.lean (self-contained, includes the two lemmas; compiles clean, ~10 s): `W2L9C.nonbasis` = the hub statement of
  79dbd0324a20 (x 0 = 0 piece of 7d055e03e48e) with the extra hypothesis det(X 0, X 1, U [f]) = 0 (written in coordinates)
  inserted before the conclusion. So any cut of this piece on det(X0, X1, U[f]) = 0 / != 0 has the = 0 side PROVED;
  the != 0 side (basis case) is the open core. Helpers: dep_nonzero (dependency of pairwise non-parallel nonzero Y has
  all coefficients nonzero), plane_id (Cramer in a plane via cross products), dot_self_ne.
  Uses: B(K0) = B(f) from fit B r 0 = 0; Y dependence; X1 || X2; U[f] != 0. Unused: J, rank Z, x 0 = 0, X0 not || X1.
- L9NonBasisRank6.lean (w2 2026-12-27, 74879651c81a; compiles clean): `nonbasis` with the unused hyps (x != 0, rank Z < 6, x 0 = 0) dropped, plus `piece_det0` = the hub statement of 74879651c81a (rank Z = 6 form, conclusion `¬ ∀ c w, test w → (v w ∉ Z ⊔ span{v[K i], i ≠ c} ↔ ok c w)`) with det(X0, X1, U[f]) = 0 inserted. Reduction used: H_c is spanned by bad-c words, so an ok-c word in hull(¬ok c) refutes the iff.
- L9RightProd.lean (w2 2026-12-27, 74879651c81a; compiles clean): W2L9R6.right_prod: finrank Z = 6 and Z <= span{u (x) (a p + b q)} => u (x) y in Z for every u and every y in span(p, q). With Y0 in the plane (W[f] = Y0) it gives X0 (x) Y0 in Z, so [K0] closes colour 0 in the right-product case of 74879651c81a.

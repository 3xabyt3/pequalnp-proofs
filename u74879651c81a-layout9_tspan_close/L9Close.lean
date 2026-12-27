import Mathlib

namespace W2L9C

/-- tensor of two integer vectors as a rational function on `Fin 3 × Fin 3` (the screen's `v w`). -/
def tens (a b : Fin 3 → ℤ) : Fin 3 × Fin 3 → ℚ := fun p => ((a p.1 * b p.2 : ℤ) : ℚ)

/-- LEMMA L2 (colour 1 / 2 of opposite layout 9): the bad span holds `X0⊗Y0`, `n⊗Y0`, `X2⊗Y2`;
`X1 ∥ X2`, `g0 Y0 + g1 Y1 + g2 Y2 = 0` with `g1 ≠ 0`, and `k X1 = s X0 + t n` (`k ≠ 0`) give `X1⊗Y1` in it. -/
theorem close_c1 (S : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) {X0 X1 X2 n Y0 Y1 Y2 : Fin 3 → ℤ}
    (hX0 : tens X0 Y0 ∈ S) (hn : tens n Y0 ∈ S) (hX2 : tens X2 Y2 ∈ S)
    {a b : ℤ} (ha : a ≠ 0) (hab : ∀ i, a * X1 i = b * X2 i)
    {g0 g1 g2 : ℤ} (hg1 : g1 ≠ 0) (hg : ∀ i, g0 * Y0 i + g1 * Y1 i + g2 * Y2 i = 0)
    {k s t : ℤ} (hk : k ≠ 0) (hst : ∀ i, k * X1 i = s * X0 i + t * n i) :
    tens X1 Y1 ∈ S := by
  have key : tens X1 Y1 = ((-(g0 : ℚ) * s) / (g1 * k)) • tens X0 Y0 + ((-(g0 : ℚ) * t) / (g1 * k)) • tens n Y0
      + ((-(g2 : ℚ) * b) / (g1 * a)) • tens X2 Y2 := by
    funext p
    obtain ⟨i, j⟩ := p
    simp only [tens, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    have h1 := hab i; have h2 := hg j; have h3 := hst i
    have qa : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have qg : (g1 : ℚ) ≠ 0 := by exact_mod_cast hg1
    have qk : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have e1 : (a : ℚ) * X1 i = b * X2 i := by exact_mod_cast h1
    have e2 : (g0 : ℚ) * Y0 j + g1 * Y1 j + g2 * Y2 j = 0 := by exact_mod_cast h2
    have e3 : (k : ℚ) * X1 i = s * X0 i + t * n i := by exact_mod_cast h3
    field_simp
    linear_combination (-(g0:ℚ) * a * Y0 j) * e3 + (-(g2:ℚ) * k * Y2 j) * e1 + ((a:ℚ) * k * X1 i) * e2
  rw [key]
  exact S.add_mem (S.add_mem (S.smul_mem _ hX0) (S.smul_mem _ hn)) (S.smul_mem _ hX2)

/-- LEMMA L3 (colour 0): the bad span holds `X1⊗Y1`, `X2⊗Y2`, `n⊗Y0`; `X1 ∥ X2` (`a X1 = b X2`, `b ≠ 0`),
`g0 Y0 + g1 Y1 + g2 Y2 = 0` with `g0 ≠ 0`, and `k X0 = s X1 + t n` (`k ≠ 0`) give `X0⊗Y0` in it. -/
theorem close_c0 (S : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) {X0 X1 X2 n Y0 Y1 Y2 : Fin 3 → ℤ}
    (hX1 : tens X1 Y1 ∈ S) (hX2 : tens X2 Y2 ∈ S) (hn : tens n Y0 ∈ S)
    {a b : ℤ} (ha : a ≠ 0) (hab : ∀ i, a * X1 i = b * X2 i)
    {g0 g1 g2 : ℤ} (hg0 : g0 ≠ 0) (hg : ∀ i, g0 * Y0 i + g1 * Y1 i + g2 * Y2 i = 0)
    {k s t : ℤ} (hk : k ≠ 0) (hst : ∀ i, k * X0 i = s * X1 i + t * n i) :
    tens X0 Y0 ∈ S := by
  -- X1⊗Y0 = -(1/g0)(g1 X1⊗Y1 + g2 X1⊗Y2), X1⊗Y2 = (b/a)... use X2 = (a/b) X1 instead
  have key : tens X0 Y0 = ((-(s : ℚ) * g1) / (k * g0)) • tens X1 Y1
      + ((-(s : ℚ) * g2 * b) / (k * g0 * a)) • tens X2 Y2 + ((t : ℚ) / k) • tens n Y0 := by
    funext p
    obtain ⟨i, j⟩ := p
    simp only [tens, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    have h1 := hab i; have h2 := hg j; have h3 := hst i
    have qa : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have qg : (g0 : ℚ) ≠ 0 := by exact_mod_cast hg0
    have qk : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have e1 : (a : ℚ) * X1 i = b * X2 i := by exact_mod_cast h1
    have e2 : (g0 : ℚ) * Y0 j + g1 * Y1 j + g2 * Y2 j = 0 := by exact_mod_cast h2
    have e3 : (k : ℚ) * X0 i = s * X1 i + t * n i := by exact_mod_cast h3
    field_simp
    linear_combination (g0 * a * Y0 j) * e3 + (-(s:ℚ) * g2 * Y2 j) * e1 + ((s:ℚ) * a * X1 i) * e2
  rw [key]
  exact S.add_mem (S.add_mem (S.smul_mem _ hX1) (S.smul_mem _ hX2)) (S.smul_mem _ hn)

end W2L9C

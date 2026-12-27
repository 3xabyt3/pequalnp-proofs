import Mathlib

namespace W2L9R6

/-- `u ⊗ w` as a function on `Fin 3 × Fin 3`. -/
def tq (u w : Fin 3 → ℚ) : Fin 3 × Fin 3 → ℚ := fun p => u p.1 * w p.2

/-- RIGHT-PRODUCT LEMMA: a 6-dimensional space of 3×3 tensors whose members are all sums of
`u ⊗ w` with `w` in a plane `span{p, q}` is all of `Q^3 ⊗ span{p, q}`; so it contains `u ⊗ y` for
every `u` and every `y` in the plane. -/
theorem right_prod (Z : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) (p q : Fin 3 → ℚ)
    (hZ : Module.finrank ℚ Z = 6)
    (hle : Z ≤ Submodule.span ℚ {t | ∃ u : Fin 3 → ℚ, ∃ a b : ℚ, t = tq u (a • p + b • q)})
    (u y : Fin 3 → ℚ) (hy : ∃ a b : ℚ, y = a • p + b • q) : tq u y ∈ Z := by
  classical
  let G : Finset (Fin 3 × Fin 3 → ℚ) :=
    (Finset.univ : Finset (Fin 3)).image (fun i => tq (Pi.single i 1) p) ∪
    (Finset.univ : Finset (Fin 3)).image (fun i => tq (Pi.single i 1) q)
  have hG : G.card ≤ 6 := by
    calc G.card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 3 + 3 := by
          gcongr <;> exact (Finset.card_image_le).trans (by simp)
      _ = 6 := rfl
  -- every u ⊗ (a p + b q) lies in span G
  have key : ∀ (u : Fin 3 → ℚ) (a b : ℚ), tq u (a • p + b • q) ∈ Submodule.span ℚ (G : Set _) := by
    intro u a b
    have hexp : tq u (a • p + b • q) =
        ∑ i : Fin 3, ((u i * a) • tq (Pi.single i 1) p + (u i * b) • tq (Pi.single i 1) q) := by
      funext ⟨i, j⟩
      simp only [tq, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
        Pi.single_apply]
      fin_cases i <;> simp <;> ring
    rw [hexp]
    refine Submodule.sum_mem _ (fun i _ => Submodule.add_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G]))
  have hspan : Submodule.span ℚ {t | ∃ u : Fin 3 → ℚ, ∃ a b : ℚ, t = tq u (a • p + b • q)} ≤
      Submodule.span ℚ (G : Set _) := by
    refine Submodule.span_le.mpr ?_
    rintro t ⟨u, a, b, rfl⟩
    exact key u a b
  have hZG : Z ≤ Submodule.span ℚ (G : Set _) := hle.trans hspan
  have hrk : Module.finrank ℚ (Submodule.span ℚ (G : Set (Fin 3 × Fin 3 → ℚ))) ≤ 6 :=
    (finrank_span_finset_le_card G).trans hG
  have heq : Z = Submodule.span ℚ (G : Set _) :=
    Submodule.eq_of_le_of_finrank_le hZG (by rw [hZ]; exact hrk)
  obtain ⟨a, b, rfl⟩ := hy
  rw [heq]; exact key u a b

end W2L9R6

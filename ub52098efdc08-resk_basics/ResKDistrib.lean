import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityResK

namespace W2ResK
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]
theorem width' {k : ℕ} {F : Set (KLine V)} {π : List (KLine V)}
    (h : IsResKDerivation k F π) : ∀ L ∈ π, ∀ T ∈ L, T.card ≤ k := by
  induction h with
  | nil => simp
  | ax _ _ hw ih => intro L hL; rcases List.mem_cons.1 hL with rfl | hL; exacts [hw, ih L hL]
  | weak _ _ _ hw ih => intro L hL; rcases List.mem_cons.1 hL with rfl | hL; exacts [hw, ih L hL]
  | andIntro _ _ _ _ hw ih => intro L hL; rcases List.mem_cons.1 hL with rfl | hL; exacts [hw, ih L hL]
  | andElim _ hC hR ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨T, T', hT, hsub, _, rfl⟩ := hR
      intro U hU
      rcases Finset.mem_union.1 hU with hU | hU
      · exact ih _ hC U (Finset.mem_of_mem_erase hU)
      · rw [Finset.mem_singleton.1 hU]; exact (Finset.card_le_card hsub).trans (ih _ hC T hT)
    · exact ih L hL
  | cut _ hC hD hR ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨T, hT, _, _, rfl⟩ := hR
      intro U hU
      rcases Finset.mem_union.1 hU with hU | hU
      · exact ih _ hC U (Finset.mem_of_mem_erase hU)
      · exact ih _ hD U (Finset.mem_sdiff.1 hU).1
    · exact ih L hL

/-- DISTRIBUTION: from derived lines `C ∋ T` and `D`, the line `C.erase T ∪ {T ∪ U | U ∈ D}`
(up to weakening) follows by `D.card` and-introductions. -/
theorem distrib {k : ℕ} {G : Set (KLine V)} {σ : List (KLine V)} {C D : KLine V} {T : KTerm V}
    (hσ : IsResKDerivation k G σ) (hC : C ∈ σ) (hT : T ∈ C) (hD : D ∈ σ)
    (hTU : ∀ U ∈ D, (T ∪ U).card ≤ k) :
    ∃ τ : List (KLine V), IsResKDerivation k G τ ∧ σ ⊆ τ ∧ τ.length ≤ σ.length + D.card ∧
      ∃ M ∈ τ, M ⊆ C.erase T ∪ D.image (T ∪ ·) := by
  have wC := width' hσ C hC
  have wD := width' hσ D hD
  have key : ∀ Q : Finset (KTerm V), Q ⊆ D →
      ∃ τ : List (KLine V), IsResKDerivation k G τ ∧ σ ⊆ τ ∧ τ.length ≤ σ.length + Q.card ∧
        ∃ X ∈ τ, D \ Q ⊆ X ∧ X ⊆ C.erase T ∪ (D \ Q) ∪ Q.image (T ∪ ·) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨σ, hσ, fun _ h => h, by simp, D, hD, by simp, by intro x hx; simp [hx]⟩
    | @insert U Q hU ih =>
      intro hQ
      obtain ⟨τ, hτ, hsub, hlen, X, hX, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hQ)
      have hUD : U ∈ D := hQ (Finset.mem_insert_self _ _)
      have hUX : U ∈ X := h1 (Finset.mem_sdiff.2 ⟨hUD, hU⟩)
      set R : KLine V := C.erase T ∪ X.erase U ∪ {T ∪ U} with hR
      have hRs : R ⊆ C.erase T ∪ (D \ insert U Q) ∪ (insert U Q).image (T ∪ ·) := by
        intro x hx
        simp only [hR, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx
        rcases hx with (hx | ⟨hxU, hxX⟩) | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.2 hx))
        · rcases Finset.mem_union.1 (h2 hxX) with hx' | hx'
          · rcases Finset.mem_union.1 hx' with hx'' | hx''
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx'')
            · obtain ⟨hxD, hxQ⟩ := Finset.mem_sdiff.1 hx''
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_sdiff.2 ⟨hxD, by simp [hxU, hxQ]⟩))
          · exact Finset.mem_union_right _ (Finset.image_subset_image (Finset.subset_insert _ _) hx')
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      have hRw : ∀ V' ∈ R, V'.card ≤ k := by
        intro V' hV'
        rcases Finset.mem_union.1 (hRs hV') with h | h
        · rcases Finset.mem_union.1 h with h | h
          · exact wC V' (Finset.mem_of_mem_erase h)
          · exact wD V' (Finset.mem_sdiff.1 h).1
        · obtain ⟨U', hU', rfl⟩ := Finset.mem_image.1 h
          exact hTU U' (hQ hU')
      refine ⟨R :: τ, .andIntro hτ (hsub hC) hX ⟨T, U, hT, hUX, rfl⟩ hRw,
        fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, R, List.mem_cons_self, ?_, hRs⟩
      · simp [Finset.card_insert_of_notMem hU]; omega
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
        simp only [hR, Finset.mem_union, Finset.mem_erase]
        exact Or.inl (Or.inr ⟨hx.2.1, h1 (Finset.mem_sdiff.2 ⟨hx.1, hx.2.2⟩)⟩)
  obtain ⟨τ, hτ, hsub, hlen, X, hX, -, h2⟩ := key D subset_rfl
  exact ⟨τ, hτ, hsub, hlen, X, hX, by simpa using h2⟩

end W2ResK

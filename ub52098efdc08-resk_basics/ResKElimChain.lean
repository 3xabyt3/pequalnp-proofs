import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityResK

namespace W2ResK
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

/-- AND-ELIM CHAIN: if `f` maps every term of a derived line `C` to a nonempty part of it, the line
`C.image f` follows by `C.card` and-eliminations. -/
theorem elim_chain {k : ℕ} {G : Set (KLine V)} {σ : List (KLine V)} {C : KLine V}
    (f : KTerm V → KTerm V) (hf : ∀ T ∈ C, f T ⊆ T ∧ (f T).Nonempty)
    (hσ : IsResKDerivation k G σ) (hC : C ∈ σ) :
    ∃ τ : List (KLine V), IsResKDerivation k G τ ∧ σ ⊆ τ ∧ τ.length ≤ σ.length + C.card ∧
      ∃ M ∈ τ, M ⊆ C.image f := by
  have key : ∀ S : Finset (KTerm V), S ⊆ C →
      ∃ τ : List (KLine V), IsResKDerivation k G τ ∧ σ ⊆ τ ∧ τ.length ≤ σ.length + S.card ∧
        ∃ M ∈ τ, C \ S ⊆ M ∧ M ⊆ (C \ S) ∪ S.image f := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨σ, hσ, fun _ h => h, by simp, C, hC, by simp, by simp⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨τ, hτ, hsub, hlen, M, hM, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hS)
      have haC : a ∈ C := hS (Finset.mem_insert_self _ _)
      have haM : a ∈ M := h1 (Finset.mem_sdiff.2 ⟨haC, ha⟩)
      obtain ⟨hfa, hfne⟩ := hf a haC
      refine ⟨(M.erase a ∪ {f a}) :: τ, .andElim hτ hM ⟨a, f a, haM, hfa, hfne, rfl⟩,
        fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, _, List.mem_cons_self, ?_, ?_⟩
      · simp [Finset.card_insert_of_notMem ha]; omega
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hx
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hx.2.1, h1 (Finset.mem_sdiff.2 ⟨hx.1, hx.2.2⟩)⟩)
      · intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · obtain ⟨hxa, hxM⟩ := Finset.mem_erase.1 hx
          rcases Finset.mem_union.1 (h2 hxM) with hx' | hx'
          · obtain ⟨hxC, hxS⟩ := Finset.mem_sdiff.1 hx'
            exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxC, by simp [hxa, hxS]⟩)
          · exact Finset.mem_union_right _ (Finset.image_subset_image (Finset.subset_insert _ _) hx')
        · rw [Finset.mem_singleton.1 hx]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
  obtain ⟨τ, hτ, hsub, hlen, M, hM, -, h2⟩ := key C subset_rfl
  exact ⟨τ, hτ, hsub, hlen, M, hM, by simpa using h2⟩

end W2ResK

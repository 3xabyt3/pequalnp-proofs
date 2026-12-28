import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityResK

namespace W2ResK
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

/-- SOUNDNESS of Res(k): an assignment satisfying every axiom satisfies every derived line. -/
theorem sound {k : ℕ} {F : Set (KLine V)} (a : V → Bool) (hF : ∀ C ∈ F, KLineSat a C)
    {π : List (KLine V)} (h : IsResKDerivation k F π) : ∀ L ∈ π, KLineSat a L := by
  induction h with
  | nil => simp
  | ax _ hC _ ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · exact hF _ hC
    · exact ih L hL
  | weak _ hC hW _ ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨S, hS, hSa⟩ := ih _ hC; exact ⟨S, hW hS, hSa⟩
    · exact ih L hL
  | andIntro _ hC hD hR _ ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨T₁, T₂, h1, h2, rfl⟩ := hR
      obtain ⟨S, hS, hSa⟩ := ih _ hC
      by_cases e1 : S = T₁
      · subst e1
        obtain ⟨S', hS', hS'a⟩ := ih _ hD
        by_cases e2 : S' = T₂
        · subst e2
          refine ⟨S ∪ S', by simp, fun l hl => ?_⟩
          rcases Finset.mem_union.1 hl with hl | hl
          · exact hSa l hl
          · exact hS'a l hl
        · exact ⟨S', by simp [Finset.mem_erase, e2, hS'], hS'a⟩
      · exact ⟨S, by simp [Finset.mem_erase, e1, hS], hSa⟩
    · exact ih L hL
  | andElim _ hC hR ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨T, T', hT, hsub, _, rfl⟩ := hR
      obtain ⟨S, hS, hSa⟩ := ih _ hC
      by_cases e : S = T
      · subst e; exact ⟨T', by simp, fun l hl => hSa l (hsub hl)⟩
      · exact ⟨S, by simp [Finset.mem_erase, e, hS], hSa⟩
    · exact ih L hL
  | cut _ hC hD hR ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨T, hT, _, _, rfl⟩ := hR
      obtain ⟨S, hS, hSa⟩ := ih _ hC
      by_cases e : S = T
      · subst e
        obtain ⟨S', hS', hS'a⟩ := ih _ hD
        refine ⟨S', Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hS', ?_⟩), hS'a⟩
        intro hin; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hin
        have h1 := hSa l hl
        have h2 := hS'a _ (Finset.mem_singleton_self _)
        simp only at h2; rw [h1] at h2; simp at h2
      · exact ⟨S, by simp [Finset.mem_erase, e, hS], hSa⟩
    · exact ih L hL

/-- a satisfiable axiom set has no derivation of the empty line -/
theorem no_empty {k : ℕ} {F : Set (KLine V)} (a : V → Bool) (hF : ∀ C ∈ F, KLineSat a C)
    {π : List (KLine V)} (h : IsResKDerivation k F π) : (∅ : KLine V) ∉ π := by
  intro he; obtain ⟨S, hS, -⟩ := sound a hF h ∅ he; simp at hS

end W2ResK

import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityResK

namespace W2ResK
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

/-- every term of every line of a Res(k) derivation has at most `k` literals -/
theorem width {k : ℕ} {F : Set (KLine V)} {π : List (KLine V)}
    (h : IsResKDerivation k F π) : ∀ L ∈ π, ∀ T ∈ L, T.card ≤ k := by
  induction h with
  | nil => simp
  | ax _ _ hw ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · exact hw
    · exact ih L hL
  | weak _ _ _ hw ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · exact hw
    · exact ih L hL
  | andIntro _ _ _ _ hw ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · exact hw
    · exact ih L hL
  | andElim _ hC hR ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨T, T', hT, hsub, _, rfl⟩ := hR
      intro U hU
      rcases Finset.mem_union.1 hU with hU | hU
      · exact ih _ hC U (Finset.mem_of_mem_erase hU)
      · rw [Finset.mem_singleton.1 hU]
        exact (Finset.card_le_card hsub).trans (ih _ hC T hT)
    · exact ih L hL
  | cut _ hC hD hR ih =>
    intro L hL; rcases List.mem_cons.1 hL with rfl | hL
    · obtain ⟨T, hT, _, _, rfl⟩ := hR
      intro U hU
      rcases Finset.mem_union.1 hU with hU | hU
      · exact ih _ hC U (Finset.mem_of_mem_erase hU)
      · exact ih _ hD U (Finset.mem_sdiff.1 hU).1
    · exact ih L hL

/-- LIFTING: join a fixed line `N` to every line. A derivation `π` from `F` gives a derivation
from `{C ∪ N | C ∈ F}` holding `L ∪ N` for every line `L` of `π`, at most twice as long. -/
theorem lift {k : ℕ} {F : Set (KLine V)} (N : KLine V) (hN : ∀ T ∈ N, T.card ≤ k)
    {π : List (KLine V)} (h : IsResKDerivation k F π) :
    ∃ σ : List (KLine V), IsResKDerivation k ((· ∪ N) '' F) σ ∧
      (∀ L ∈ π, L ∪ N ∈ σ) ∧ σ.length ≤ 2 * π.length := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @ax π C _ hC hw ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    refine ⟨(C ∪ N) :: σ, .ax hσ ⟨C, hC, rfl⟩ ?_, ?_, ?_⟩
    · intro T hT; rcases Finset.mem_union.1 hT with hT | hT
      · exact hw T hT
      · exact hN T hT
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem L hL)
    · simp; omega
  | @weak π C D _ hC hW hw ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    refine ⟨(D ∪ N) :: σ, .weak hσ (hmem C hC) (Finset.union_subset_union hW subset_rfl) ?_, ?_, ?_⟩
    · intro T hT; rcases Finset.mem_union.1 hT with hT | hT
      · exact hw T hT
      · exact hN T hT
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem L hL)
    · simp; omega
  | @andIntro π C D R h0 hC hD hR hw ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    obtain ⟨T₁, T₂, h1, h2, rfl⟩ := hR
    set R0 : KLine V := ((C ∪ N).erase T₁ ∪ (D ∪ N).erase T₂) ∪ {T₁ ∪ T₂} with hR0
    have hsub : R0 ⊆ ((C.erase T₁ ∪ D.erase T₂) ∪ {T₁ ∪ T₂}) ∪ N := by
      intro x hx
      simp only [hR0, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx ⊢
      tauto
    have hwR : ∀ T ∈ ((C.erase T₁ ∪ D.erase T₂) ∪ {T₁ ∪ T₂}) ∪ N, T.card ≤ k := by
      intro T hT; rcases Finset.mem_union.1 hT with hT | hT
      · exact hw T hT
      · exact hN T hT
    have s1 : IsResKDerivation k ((· ∪ N) '' F) (R0 :: σ) :=
      .andIntro hσ (hmem C hC) (hmem D hD)
        ⟨T₁, T₂, Finset.mem_union_left _ h1, Finset.mem_union_left _ h2, rfl⟩
        (fun T hT => hwR T (hsub hT))
    refine ⟨_ :: R0 :: σ, .weak s1 List.mem_cons_self hsub hwR, ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem L hL))
    · simp; omega
  | @andElim π C R h0 hC hR ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    have hW := width (IsResKDerivation.andElim h0 hC hR) R List.mem_cons_self
    obtain ⟨T, T', hT, hsub', hne, rfl⟩ := hR
    set R0 : KLine V := (C ∪ N).erase T ∪ {T'} with hR0
    have hsub : R0 ⊆ (C.erase T ∪ {T'}) ∪ N := by
      intro x hx
      simp only [hR0, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hx ⊢
      tauto
    have hwR : ∀ U ∈ (C.erase T ∪ {T'}) ∪ N, U.card ≤ k := by
      intro U hU; rcases Finset.mem_union.1 hU with hU | hU
      · exact hW U hU
      · exact hN U hU
    have s1 : IsResKDerivation k ((· ∪ N) '' F) (R0 :: σ) :=
      .andElim hσ (hmem C hC) ⟨T, T', Finset.mem_union_left _ hT, hsub', hne, rfl⟩
    refine ⟨_ :: R0 :: σ, .weak s1 List.mem_cons_self hsub hwR, ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem L hL))
    · simp; omega
  | @cut π C D R h0 hC hD hR ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    have hW := width (IsResKDerivation.cut h0 hC hD hR) R List.mem_cons_self
    obtain ⟨T, hT, hne, hneg, rfl⟩ := hR
    set R0 : KLine V := (C ∪ N).erase T ∪ ((D ∪ N) \ T.image (fun l => ({(l.1, !l.2)} : KTerm V)))
      with hR0
    have hsub : R0 ⊆ (C.erase T ∪ (D \ T.image (fun l => ({(l.1, !l.2)} : KTerm V)))) ∪ N := by
      intro x hx
      simp only [hR0, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff] at hx ⊢
      tauto
    have hwR : ∀ U ∈ (C.erase T ∪ (D \ T.image (fun l => ({(l.1, !l.2)} : KTerm V)))) ∪ N,
        U.card ≤ k := by
      intro U hU; rcases Finset.mem_union.1 hU with hU | hU
      · exact hW U hU
      · exact hN U hU
    have s1 : IsResKDerivation k ((· ∪ N) '' F) (R0 :: σ) :=
      .cut hσ (hmem C hC) (hmem D hD)
        ⟨T, Finset.mem_union_left _ hT, hne, fun l hl => Finset.mem_union_left _ (hneg l hl), rfl⟩
    refine ⟨_ :: R0 :: σ, .weak s1 List.mem_cons_self hsub hwR, ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem L hL))
    · simp; omega

end W2ResK

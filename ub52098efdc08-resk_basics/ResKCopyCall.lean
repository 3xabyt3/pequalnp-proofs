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

/-- the line holds a term made true by setting the literal `p` true -/
def LTrue (p : Literal V) (L : KLine V) : Prop := ∃ T ∈ L, T ⊆ {p}

/-- restriction of a line by the literal `p` set true: drop terms holding the opposite literal,
erase `p` from the others -/
def restrL (p : Literal V) (L : KLine V) : KLine V :=
  (L.filter (fun T => (p.1, !p.2) ∉ T)).image (fun T => T.erase p)

theorem mem_restrL {p : Literal V} {L : KLine V} {U : KTerm V} :
    U ∈ restrL p L ↔ ∃ T ∈ L, (p.1, !p.2) ∉ T ∧ T.erase p = U := by
  simp [restrL, and_assoc]

theorem restrL_sub {p : Literal V} {L M : KLine V}
    (h : ∀ T ∈ L, (p.1, !p.2) ∉ T → T ∈ M) : restrL p L ⊆ restrL p M := by
  intro U hU; obtain ⟨T, hT, hq, rfl⟩ := mem_restrL.1 hU
  exact mem_restrL.2 ⟨T, h T hT hq, hq, rfl⟩

theorem restrL_width {p : Literal V} {L : KLine V} {k : ℕ} (h : ∀ T ∈ L, T.card ≤ k) :
    ∀ U ∈ restrL p L, U.card ≤ k := by
  intro U hU; obtain ⟨T, hT, _, rfl⟩ := mem_restrL.1 hU
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (h T hT)

theorem q_ne_p (p : Literal V) : ((p.1, !p.2) : Literal V) ≠ p := by
  intro h; have := congrArg Prod.snd h; simp at this

theorem sub_p_of_erase {p : Literal V} {T : KTerm V} (h : T.erase p = ∅) : T ⊆ {p} := by
  intro x hx; by_contra hne; rw [Finset.mem_singleton] at hne
  have : x ∈ T.erase p := Finset.mem_erase.2 ⟨hne, hx⟩
  rw [h] at this; simp at this

/-- RESTRICTION: setting the literal `p` true in a Res(k) derivation from `F` gives a derivation
from the restricted non-true axioms that holds the restriction of every non-true line. -/
theorem restrict {k : ℕ} {F : Set (KLine V)} (p : Literal V) {π : List (KLine V)}
    (h : IsResKDerivation k F π) :
    ∃ σ : List (KLine V), IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) σ ∧
      (∀ L ∈ π, ¬ LTrue p L → restrL p L ∈ σ) ∧ σ.length ≤ 2 * π.length := by
  -- generic finishing step: a line `M ∈ σ` with `M ⊆ restrL p R` gives `restrL p R` by weakening
  have fin : ∀ {σ : List (KLine V)} {R M : KLine V} {π : List (KLine V)},
      IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) σ → M ∈ σ →
      M ⊆ restrL p R → (∀ T ∈ R, T.card ≤ k) →
      (∀ L ∈ π, ¬ LTrue p L → restrL p L ∈ σ) → σ.length ≤ 2 * π.length →
      ∃ σ' : List (KLine V), IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) σ' ∧
        (∀ L ∈ R :: π, ¬ LTrue p L → restrL p L ∈ σ') ∧ σ'.length ≤ 2 * (R :: π).length := by
    intro σ R M π hσ hM hMR hw hmem hlen
    refine ⟨restrL p R :: σ, .weak hσ hM hMR (restrL_width hw), ?_, ?_⟩
    · intro L hL hT; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem L hL hT)
    · simp; omega
  -- same with one more rule line in front
  have fin2 : ∀ {σ : List (KLine V)} {R M : KLine V} {π : List (KLine V)},
      IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) (M :: σ) →
      M ⊆ restrL p R → (∀ T ∈ R, T.card ≤ k) →
      (∀ L ∈ π, ¬ LTrue p L → restrL p L ∈ σ) → σ.length ≤ 2 * π.length →
      ∃ σ' : List (KLine V), IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) σ' ∧
        (∀ L ∈ R :: π, ¬ LTrue p L → restrL p L ∈ σ') ∧ σ'.length ≤ 2 * (R :: π).length := by
    intro σ R M π hσ hMR hw hmem hlen
    refine ⟨restrL p R :: M :: σ, .weak hσ List.mem_cons_self hMR (restrL_width hw), ?_, ?_⟩
    · intro L hL hT; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem L hL hT))
    · simp; omega
  -- a true line needs nothing
  have skip : ∀ {σ : List (KLine V)} {R : KLine V} {π : List (KLine V)},
      IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) σ → LTrue p R →
      (∀ L ∈ π, ¬ LTrue p L → restrL p L ∈ σ) → σ.length ≤ 2 * π.length →
      ∃ σ' : List (KLine V), IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) σ' ∧
        (∀ L ∈ R :: π, ¬ LTrue p L → restrL p L ∈ σ') ∧ σ'.length ≤ 2 * (R :: π).length := by
    intro σ R π hσ hR hmem hlen
    refine ⟨σ, hσ, ?_, by simp; omega⟩
    intro L hL hT; rcases List.mem_cons.1 hL with rfl | hL
    · exact absurd hR hT
    · exact hmem L hL hT
  have hqp := q_ne_p p
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @ax π C h0 hC hw ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    by_cases hT : LTrue p C
    · exact skip hσ hT hmem hlen
    · refine ⟨restrL p C :: σ, .ax hσ ⟨C, ⟨hC, hT⟩, rfl⟩ (restrL_width hw), ?_, ?_⟩
      · intro L hL hT'; rcases List.mem_cons.1 hL with rfl | hL
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem L hL hT')
      · simp; omega
  | @weak π C D h0 hC hW hw ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    by_cases hT : LTrue p D
    · exact skip hσ hT hmem hlen
    · have hCT : ¬ LTrue p C := fun ⟨S, hS, hS'⟩ => hT ⟨S, hW hS, hS'⟩
      exact fin hσ (hmem C hC hCT) (restrL_sub fun T hT _ => hW hT) hw hmem hlen
  | @andIntro π C D R h0 hC hD hR hw ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    by_cases hRT : LTrue p R
    · exact skip hσ hRT hmem hlen
    obtain ⟨T₁, T₂, h1, h2, rfl⟩ := hR
    have inR : ∀ S, S ∈ C.erase T₁ ∪ D.erase T₂ ∪ {T₁ ∪ T₂} → ¬ S ⊆ {p} :=
      fun S hS hSp => hRT ⟨S, hS, hSp⟩
    by_cases hCT : LTrue p C
    · obtain ⟨S, hS, hSp⟩ := hCT
      have hS1 : S = T₁ := by
        by_contra hne; exact inR S (by simp [Finset.mem_erase, hne, hS]) hSp
      subst hS1
      have hDT : ¬ LTrue p D := by
        rintro ⟨S', hS', hS'p⟩
        by_cases he : S' = T₂
        · subst he; exact inR (S ∪ S') (by simp) (Finset.union_subset hSp hS'p)
        · exact inR S' (by simp [Finset.mem_erase, he, hS']) hS'p
      refine fin hσ (hmem D hD hDT) ?_ hw hmem hlen
      intro U hU; obtain ⟨T, hT, hq, rfl⟩ := mem_restrL.1 hU
      by_cases he : T = T₂
      · subst he
        refine mem_restrL.2 ⟨S ∪ T, by simp, ?_, ?_⟩
        · simp only [Finset.mem_union, not_or]; exact ⟨fun h => hqp (Finset.mem_singleton.1 (hSp h)), hq⟩
        · ext x; simp only [Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hx, hx' | hx'⟩
            · exact absurd (Finset.mem_singleton.1 (hSp hx')) hx
            · exact ⟨hx, hx'⟩
          · rintro ⟨hx, hx'⟩; exact ⟨hx, Or.inr hx'⟩
      · exact mem_restrL.2 ⟨T, by simp [Finset.mem_erase, he, hT], hq, rfl⟩
    by_cases hDT : LTrue p D
    · obtain ⟨S, hS, hSp⟩ := hDT
      have hS2 : S = T₂ := by
        by_contra hne; exact inR S (by simp [Finset.mem_erase, hne, hS]) hSp
      subst hS2
      refine fin hσ (hmem C hC hCT) ?_ hw hmem hlen
      intro U hU; obtain ⟨T, hT, hq, rfl⟩ := mem_restrL.1 hU
      by_cases he : T = T₁
      · subst he
        refine mem_restrL.2 ⟨T ∪ S, by simp, ?_, ?_⟩
        · simp only [Finset.mem_union, not_or]; exact ⟨hq, fun h => hqp (Finset.mem_singleton.1 (hSp h))⟩
        · ext x; simp only [Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hx, hx' | hx'⟩
            · exact ⟨hx, hx'⟩
            · exact absurd (Finset.mem_singleton.1 (hSp hx')) hx
          · rintro ⟨hx, hx'⟩; exact ⟨hx, Or.inl hx'⟩
      · exact mem_restrL.2 ⟨T, by simp [Finset.mem_erase, he, hT], hq, rfl⟩
    by_cases hq1 : (p.1, !p.2) ∈ T₁
    · refine fin hσ (hmem C hC hCT) (restrL_sub fun T hT hq => ?_) hw hmem hlen
      have : T ≠ T₁ := by rintro rfl; exact hq hq1
      simp [Finset.mem_erase, this, hT]
    by_cases hq2 : (p.1, !p.2) ∈ T₂
    · refine fin hσ (hmem D hD hDT) (restrL_sub fun T hT hq => ?_) hw hmem hlen
      have : T ≠ T₂ := by rintro rfl; exact hq hq2
      simp [Finset.mem_erase, this, hT]
    have m1 : T₁.erase p ∈ restrL p C := mem_restrL.2 ⟨T₁, h1, hq1, rfl⟩
    have m2 : T₂.erase p ∈ restrL p D := mem_restrL.2 ⟨T₂, h2, hq2, rfl⟩
    set R0 : KLine V := ((restrL p C).erase (T₁.erase p) ∪ (restrL p D).erase (T₂.erase p)) ∪
      {T₁.erase p ∪ T₂.erase p} with hR0
    have hsub : R0 ⊆ restrL p (C.erase T₁ ∪ D.erase T₂ ∪ {T₁ ∪ T₂}) := by
      intro U hU
      simp only [hR0, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hU
      rcases hU with (⟨hne, hU⟩ | ⟨hne, hU⟩) | rfl
      · obtain ⟨T, hT, hq, rfl⟩ := mem_restrL.1 hU
        have : T ≠ T₁ := by rintro rfl; exact hne rfl
        exact mem_restrL.2 ⟨T, by simp [Finset.mem_erase, this, hT], hq, rfl⟩
      · obtain ⟨T, hT, hq, rfl⟩ := mem_restrL.1 hU
        have : T ≠ T₂ := by rintro rfl; exact hne rfl
        exact mem_restrL.2 ⟨T, by simp [Finset.mem_erase, this, hT], hq, rfl⟩
      · refine mem_restrL.2 ⟨T₁ ∪ T₂, by simp, ?_, ?_⟩
        · simp only [Finset.mem_union, not_or]; exact ⟨hq1, hq2⟩
        · ext x; simp [Finset.mem_erase]; tauto
    have hwR := restrL_width (p := p) hw
    exact fin2 (.andIntro hσ (hmem C hC hCT) (hmem D hD hDT) ⟨_, _, m1, m2, rfl⟩
      (fun T hT => hwR T (hsub hT))) hsub hw hmem hlen
  | @andElim π C R h0 hC hR ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    have hw := width' (IsResKDerivation.andElim h0 hC hR) R List.mem_cons_self
    by_cases hRT : LTrue p R
    · exact skip hσ hRT hmem hlen
    obtain ⟨T, T', hT, hsub', hne, rfl⟩ := hR
    have inR : ∀ S, S ∈ C.erase T ∪ {T'} → ¬ S ⊆ {p} := fun S hS hSp => hRT ⟨S, hS, hSp⟩
    have hCT : ¬ LTrue p C := by
      rintro ⟨S, hS, hSp⟩
      by_cases he : S = T
      · subst he; exact inR T' (by simp) (hsub'.trans hSp)
      · exact inR S (by simp [Finset.mem_erase, he, hS]) hSp
    by_cases hq : (p.1, !p.2) ∈ T
    · refine fin hσ (hmem C hC hCT) (restrL_sub fun S hS hqS => ?_) hw hmem hlen
      have : S ≠ T := by rintro rfl; exact hqS hq
      simp [Finset.mem_erase, this, hS]
    have hq' : (p.1, !p.2) ∉ T' := fun h => hq (hsub' h)
    have hne' : (T'.erase p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      exact inR T' (by simp) (sub_p_of_erase he)
    set R0 : KLine V := (restrL p C).erase (T.erase p) ∪ {T'.erase p} with hR0
    have hsub : R0 ⊆ restrL p (C.erase T ∪ {T'}) := by
      intro U hU
      simp only [hR0, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hU
      rcases hU with ⟨hne2, hU⟩ | rfl
      · obtain ⟨S, hS, hqS, rfl⟩ := mem_restrL.1 hU
        have : S ≠ T := by rintro rfl; exact hne2 rfl
        exact mem_restrL.2 ⟨S, by simp [Finset.mem_erase, this, hS], hqS, rfl⟩
      · exact mem_restrL.2 ⟨T', by simp, hq', rfl⟩
    exact fin2 (.andElim hσ (hmem C hC hCT)
      ⟨T.erase p, T'.erase p, mem_restrL.2 ⟨T, hT, hq, rfl⟩, Finset.erase_subset_erase _ hsub',
        hne', rfl⟩) hsub hw hmem hlen
  | @cut π C D R h0 hC hD hR ih =>
    obtain ⟨σ, hσ, hmem, hlen⟩ := ih
    have hw := width' (IsResKDerivation.cut h0 hC hD hR) R List.mem_cons_self
    by_cases hRT : LTrue p R
    · exact skip hσ hRT hmem hlen
    obtain ⟨T, hT, hne, hneg, rfl⟩ := hR
    set NG : KLine V := T.image (fun l => ({(l.1, !l.2)} : KTerm V)) with hNG
    have inR : ∀ S, S ∈ C.erase T ∪ (D \ NG) → ¬ S ⊆ {p} := fun S hS hSp => hRT ⟨S, hS, hSp⟩
    by_cases hCT : LTrue p C
    · obtain ⟨S, hS, hSp⟩ := hCT
      have hST : S = T := by
        by_contra he; exact inR S (by simp [Finset.mem_erase, he, hS]) hSp
      subst hST
      -- T = {p}
      have hTp : S = {p} := Finset.Subset.antisymm hSp (by
        obtain ⟨x, hx⟩ := hne; have := Finset.mem_singleton.1 (hSp hx); subst this
        exact Finset.singleton_subset_iff.2 hx)
      subst hTp
      have hNGe : NG = {{(p.1, !p.2)}} := by simp [hNG]
      have hDT : ¬ LTrue p D := by
        rintro ⟨S', hS', hS'p⟩
        refine inR S' (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hS', ?_⟩)) hS'p
        rw [hNGe, Finset.mem_singleton]; rintro rfl
        exact hqp (Finset.mem_singleton.1 (hS'p (Finset.mem_singleton_self _)))
      refine fin hσ (hmem D hD hDT) (restrL_sub fun S hS hqS => ?_) hw hmem hlen
      refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hS, ?_⟩)
      rw [hNGe, Finset.mem_singleton]; rintro rfl; exact hqS (Finset.mem_singleton_self _)
    by_cases hq : (p.1, !p.2) ∈ T
    · refine fin hσ (hmem C hC hCT) (restrL_sub fun S hS hqS => ?_) hw hmem hlen
      have : S ≠ T := by rintro rfl; exact hqS hq
      simp [Finset.mem_erase, this, hS]
    have hDT : ¬ LTrue p D := by
      rintro ⟨S', hS', hS'p⟩
      by_cases hin : S' ∈ NG
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hin
        have := Finset.mem_singleton.1 (hS'p (Finset.mem_singleton_self _))
        apply hq; convert hl using 1; rw [← this]; simp
      · exact inR S' (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hS', hin⟩)) hS'p
    have hne' : (T.erase p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      exact hCT ⟨T, hT, sub_p_of_erase he⟩
    have negmem : ∀ l ∈ T.erase p, ({(l.1, !l.2)} : KTerm V) ∈ restrL p D := by
      intro l hl
      obtain ⟨hlp, hlT⟩ := Finset.mem_erase.1 hl
      refine mem_restrL.2 ⟨{(l.1, !l.2)}, hneg l hlT, ?_, ?_⟩
      · rw [Finset.mem_singleton]; intro h; apply hlp
        ext <;> simp_all
      · apply Finset.erase_eq_of_notMem; rw [Finset.mem_singleton]; intro h
        apply hq; convert hlT using 1; rw [h]; simp
    set R0 : KLine V := (restrL p C).erase (T.erase p) ∪
      (restrL p D \ (T.erase p).image (fun l => ({(l.1, !l.2)} : KTerm V))) with hR0
    have hsub : R0 ⊆ restrL p (C.erase T ∪ (D \ NG)) := by
      intro U hU
      simp only [hR0, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff] at hU
      rcases hU with ⟨hne2, hU⟩ | ⟨hU, hnot⟩
      · obtain ⟨S, hS, hqS, rfl⟩ := mem_restrL.1 hU
        have : S ≠ T := by rintro rfl; exact hne2 rfl
        exact mem_restrL.2 ⟨S, by simp [Finset.mem_erase, this, hS], hqS, rfl⟩
      · obtain ⟨S, hS, hqS, rfl⟩ := mem_restrL.1 hU
        refine mem_restrL.2 ⟨S, Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hS, ?_⟩), hqS, rfl⟩
        intro hin; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hin
        have hlp : l ≠ p := by
          rintro rfl; exact hqS (Finset.mem_singleton_self _)
        apply hnot
        refine Finset.mem_image.2 ⟨l, Finset.mem_erase.2 ⟨hlp, hl⟩, ?_⟩
        symm; apply Finset.erase_eq_of_notMem; rw [Finset.mem_singleton]; intro h
        apply hq; convert hl using 1; rw [h]; simp
    have hwR := restrL_width (p := p) hw
    exact fin2 (.cut hσ (hmem C hC hCT) (hmem D hD hDT)
      ⟨T.erase p, mem_restrL.2 ⟨T, hT, hq, rfl⟩, hne', negmem, rfl⟩) hsub hw hmem hlen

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
    have hW := width' (IsResKDerivation.andElim h0 hC hR) R List.mem_cons_self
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
    have hW := width' (IsResKDerivation.cut h0 hC hD hR) R List.mem_cons_self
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


/-- AXIOM SUBSTITUTION: a derivation from `G`, where every line of `G` can be appended to any
derivation from `F` within `B` lines, becomes a derivation from `F` extending a given one. -/
theorem subst_axioms {k : ℕ} {F G : Set (KLine V)} (B : ℕ)
    (hG : ∀ C ∈ G, ∀ ρ : List (KLine V), IsResKDerivation k F ρ →
      ∃ ρ' : List (KLine V), IsResKDerivation k F ρ' ∧ ρ ⊆ ρ' ∧ ρ'.length ≤ ρ.length + B ∧ C ∈ ρ')
    {ρ0 : List (KLine V)} (h0 : IsResKDerivation k F ρ0)
    {τ : List (KLine V)} (hτ : IsResKDerivation k G τ) :
    ∃ ρ : List (KLine V), IsResKDerivation k F ρ ∧ ρ0 ⊆ ρ ∧ (∀ L ∈ τ, L ∈ ρ) ∧
      ρ.length ≤ ρ0.length + (B + 1) * τ.length := by
  induction hτ with
  | nil => exact ⟨ρ0, h0, fun _ h => h, by simp, by simp⟩
  | @ax τ C _ hC _ ih =>
    obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
    obtain ⟨ρ', hρ', hsub', hlen', hC'⟩ := hG C hC ρ hρ
    refine ⟨ρ', hρ', fun x hx => hsub' (hsub hx), ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact hC'
      · exact hsub' (hmem L hL)
    · simp only [List.length_cons]; nlinarith
  | @weak τ C D _ hC hW hw ih =>
    obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
    refine ⟨D :: ρ, .weak hρ (hmem C hC) hW hw, fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem L hL)
    · simp only [List.length_cons]; nlinarith
  | @andIntro τ C D R _ hC hD hR hw ih =>
    obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
    refine ⟨R :: ρ, .andIntro hρ (hmem C hC) (hmem D hD) hR hw,
      fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem L hL)
    · simp only [List.length_cons]; nlinarith
  | @andElim τ C R _ hC hR ih =>
    obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
    refine ⟨R :: ρ, .andElim hρ (hmem C hC) hR, fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem L hL)
    · simp only [List.length_cons]; nlinarith
  | @cut τ C D R _ hC hD hR ih =>
    obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
    refine ⟨R :: ρ, .cut hρ (hmem C hC) (hmem D hD) hR, fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
    · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem L hL)
    · simp only [List.length_cons]; nlinarith

/-- a restricted axiom joined with the one-literal term of the opposite literal follows from the
axiom by one axiom line, `W` and-eliminations and one weakening -/
theorem restr_axiom {k : ℕ} (hk : 1 ≤ k) {F : Set (KLine V)} (p : Literal V) {W : ℕ}
    {C : KLine V} (hCF : C ∈ F) (hCW : C.card ≤ W) (hCw : ∀ T ∈ C, T.card ≤ k)
    (hCT : ¬ LTrue p C) (ρ : List (KLine V)) (hρ : IsResKDerivation k F ρ) :
    ∃ ρ' : List (KLine V), IsResKDerivation k F ρ' ∧ ρ ⊆ ρ' ∧ ρ'.length ≤ ρ.length + (W + 2) ∧
      restrL p C ∪ {({(p.1, !p.2)} : KTerm V)} ∈ ρ' := by
  have h1 : IsResKDerivation k F (C :: ρ) := .ax hρ hCF hCw
  set f : KTerm V → KTerm V := fun T => if (p.1, !p.2) ∈ T then {(p.1, !p.2)} else T.erase p with hf
  have hfp : ∀ T ∈ C, f T ⊆ T ∧ (f T).Nonempty := by
    intro T hT
    by_cases hq : (p.1, !p.2) ∈ T
    · simp only [hf, hq, if_true]; exact ⟨Finset.singleton_subset_iff.2 hq, Finset.singleton_nonempty _⟩
    · simp only [hf, hq, if_false]
      refine ⟨Finset.erase_subset _ _, ?_⟩
      rw [Finset.nonempty_iff_ne_empty]; intro he; exact hCT ⟨T, hT, sub_p_of_erase he⟩
  obtain ⟨τ, hτ, hsub, hlen, M, hM, hMs⟩ := elim_chain f hfp h1 List.mem_cons_self
  have hMR : M ⊆ restrL p C ∪ {({(p.1, !p.2)} : KTerm V)} := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (hMs hx)
    by_cases hq : (p.1, !p.2) ∈ T
    · simp only [hf, hq, if_true]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · simp only [hf, hq, if_false]; exact Finset.mem_union_left _ (mem_restrL.2 ⟨T, hT, hq, rfl⟩)
  have hwid : ∀ T ∈ restrL p C ∪ {({(p.1, !p.2)} : KTerm V)}, T.card ≤ k := by
    intro T hT; rcases Finset.mem_union.1 hT with hT | hT
    · exact restrL_width hCw T hT
    · rw [Finset.mem_singleton.1 hT]; simpa using hk
  refine ⟨_ :: τ, .weak hτ hM hMR hwid, fun x hx => List.mem_cons_of_mem _ (hsub (List.mem_cons_of_mem _ hx)),
    ?_, List.mem_cons_self⟩
  simp only [List.length_cons] at hlen ⊢; omega

/-- CASE SPLIT on a literal `p`: refutations (lines containing `∅`) of `F` restricted by `p` true and
by `p` false give a refutation of `F`; every axiom has at most `W` terms of width `≤ k`. -/
theorem case_split {k : ℕ} (hk : 1 ≤ k) {F : Set (KLine V)} (p : Literal V) {W : ℕ}
    (hFW : ∀ C ∈ F, C.card ≤ W) (hFw : ∀ C ∈ F, ∀ T ∈ C, T.card ≤ k)
    {σ1 σ2 : List (KLine V)}
    (h1 : IsResKDerivation k (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}) σ1) (e1 : (∅ : KLine V) ∈ σ1)
    (h2 : IsResKDerivation k (restrL (p.1, !p.2) '' {C | C ∈ F ∧ ¬ LTrue (p.1, !p.2) C}) σ2)
    (e2 : (∅ : KLine V) ∈ σ2) :
    ∃ σ : List (KLine V), IsResKDerivation k F σ ∧ (∅ : KLine V) ∈ σ ∧
      σ.length ≤ 2 * (W + 3) * (σ1.length + σ2.length) + 1 := by
  set q : Literal V := (p.1, !p.2) with hq
  have hqq : ((q.1, !q.2) : Literal V) = p := by simp [hq]
  have hN1 : ∀ T ∈ ({({q} : KTerm V)} : KLine V), T.card ≤ k := by
    intro T hT; rw [Finset.mem_singleton.1 hT]; simpa using hk
  have hN2 : ∀ T ∈ ({({p} : KTerm V)} : KLine V), T.card ≤ k := by
    intro T hT; rw [Finset.mem_singleton.1 hT]; simpa using hk
  obtain ⟨τ1, hτ1, hm1, hl1⟩ := lift {({q} : KTerm V)} hN1 h1
  obtain ⟨τ2, hτ2, hm2, hl2⟩ := lift {({p} : KTerm V)} hN2 h2
  have hG1 : ∀ C ∈ (· ∪ {({q} : KTerm V)}) '' (restrL p '' {C | C ∈ F ∧ ¬ LTrue p C}),
      ∀ ρ : List (KLine V), IsResKDerivation k F ρ →
      ∃ ρ' : List (KLine V), IsResKDerivation k F ρ' ∧ ρ ⊆ ρ' ∧ ρ'.length ≤ ρ.length + (W + 2) ∧
        C ∈ ρ' := by
    rintro _ ⟨_, ⟨C, ⟨hCF, hCT⟩, rfl⟩, rfl⟩ ρ hρ
    exact restr_axiom hk p hCF (hFW C hCF) (hFw C hCF) hCT ρ hρ
  have hG2 : ∀ C ∈ (· ∪ {({p} : KTerm V)}) '' (restrL q '' {C | C ∈ F ∧ ¬ LTrue q C}),
      ∀ ρ : List (KLine V), IsResKDerivation k F ρ →
      ∃ ρ' : List (KLine V), IsResKDerivation k F ρ' ∧ ρ ⊆ ρ' ∧ ρ'.length ≤ ρ.length + (W + 2) ∧
        C ∈ ρ' := by
    rintro _ ⟨_, ⟨C, ⟨hCF, hCT⟩, rfl⟩, rfl⟩ ρ hρ
    have := restr_axiom hk q hCF (hFW C hCF) (hFw C hCF) hCT ρ hρ
    rwa [hqq] at this
  obtain ⟨ρ1, hρ1, -, hin1, hlen1⟩ := subst_axioms (W + 2) hG1 (ρ0 := []) .nil hτ1
  obtain ⟨ρ2, hρ2, hsub2, hin2, hlen2⟩ := subst_axioms (W + 2) hG2 hρ1 hτ2
  have hQ : ({({q} : KTerm V)} : KLine V) ∈ ρ2 := hsub2 (hin1 _ (by simpa using hm1 ∅ e1))
  have hP : ({({p} : KTerm V)} : KLine V) ∈ ρ2 := hin2 _ (by simpa using hm2 ∅ e2)
  refine ⟨∅ :: ρ2, .cut hρ2 hP hQ ⟨{p}, Finset.mem_singleton_self _, Finset.singleton_nonempty _, ?_, ?_⟩,
    List.mem_cons_self, ?_⟩
  · intro l hl; rw [Finset.mem_singleton.1 hl]; simp [hq]
  · ext x; simp [hq]
  · simp only [List.length_cons, List.length_nil] at hlen1 hlen2 ⊢; nlinarith

variable {V : Type} [DecidableEq V] {P h d h' P' : ℕ}

/-- COPY construction (consult for b52098efdc08): new pigeon `k` is copy `(e k).2` of old pigeon
`(e k).1`; it keeps that pigeon's terms at old holes in `S`, moved to new hole `f a c`. -/
def copyA (A : Fin P → Finset (Fin h × KTerm V)) (S : Finset (Fin h)) (e : Fin P' → Fin P × Fin d)
    (f : Fin h → Fin d → Fin h') (k : Fin P') : Finset (Fin h' × KTerm V) :=
  ((A (e k).1).filter (fun x => x.1 ∈ S)).image (fun x => (f x.1 (e k).2, x.2))

/-- the side line: every term of a pigeon of `B` at a hole outside `S` -/
def copyW (A : Fin P → Finset (Fin h × KTerm V)) (S : Finset (Fin h)) (B : Finset (Fin P)) :
    KLine V :=
  B.biUnion (fun i => ((A i).filter (fun x => x.1 ∉ S)).image Prod.snd)

theorem copy_pigeon (A : Fin P → Finset (Fin h × KTerm V)) (S : Finset (Fin h))
    (B : Finset (Fin P)) (e : Fin P' → Fin P × Fin d) (f : Fin h → Fin d → Fin h') (k : Fin P')
    (hk : (e k).1 ∈ B) :
    (A (e k).1).image Prod.snd ⊆ (copyA A S e f k).image Prod.snd ∪ copyW A S B := by
  intro T hT
  obtain ⟨⟨a, T⟩, hx, rfl⟩ := Finset.mem_image.1 hT
  by_cases ha : a ∈ S
  · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(f a (e k).2, T), ?_, rfl⟩)
    exact Finset.mem_image.2 ⟨(a, T), Finset.mem_filter.2 ⟨hx, ha⟩, rfl⟩
  · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(e k).1, hk, ?_⟩)
    exact Finset.mem_image.2 ⟨(a, T), Finset.mem_filter.2 ⟨hx, ha⟩, rfl⟩

theorem copy_hole (A : Fin P → Finset (Fin h × KTerm V)) (S : Finset (Fin h))
    (e : Fin P' → Fin P × Fin d) (he : Function.Injective e) (f : Fin h → Fin d → Fin h')
    (hf : ∀ a ∈ S, ∀ a' ∈ S, ∀ c c', f a c = f a' c' → a = a' ∧ c = c')
    {k k' : Fin P'} (hkk : k ≠ k') {b : Fin h'} {T U : KTerm V}
    (hT : (b, T) ∈ copyA A S e f k) (hU : (b, U) ∈ copyA A S e f k') :
    ∃ a, (e k).1 ≠ (e k').1 ∧ (a, T) ∈ A (e k).1 ∧ (a, U) ∈ A (e k').1 := by
  obtain ⟨⟨a, T0⟩, hx, hxe⟩ := Finset.mem_image.1 hT
  obtain ⟨⟨a', U0⟩, hy, hye⟩ := Finset.mem_image.1 hU
  obtain ⟨hxA, haS⟩ := Finset.mem_filter.1 hx
  obtain ⟨hyA, ha'S⟩ := Finset.mem_filter.1 hy
  simp only [Prod.mk.injEq] at hxe hye
  obtain ⟨hb1, rfl⟩ := hxe
  obtain ⟨hb2, rfl⟩ := hye
  obtain ⟨rfl, hc⟩ := hf a haS a' ha'S _ _ (hb1.trans hb2.symm)
  refine ⟨a, ?_, hxA, hyA⟩
  intro hi; apply hkk; apply he; exact Prod.ext hi hc

theorem copy_card (A : Fin P → Finset (Fin h × KTerm V)) (S : Finset (Fin h))
    (e : Fin P' → Fin P × Fin d) (f : Fin h → Fin d → Fin h') (k : Fin P') :
    (copyA A S e f k).card ≤ (A (e k).1).card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem copy_terms (A : Fin P → Finset (Fin h × KTerm V)) (S : Finset (Fin h))
    (e : Fin P' → Fin P × Fin d) (f : Fin h → Fin d → Fin h') (k : Fin P') :
    ∀ x ∈ copyA A S e f k, ∃ a, (a, x.2) ∈ A (e k).1 := by
  intro x hx
  obtain ⟨⟨a, T⟩, hy, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨a, (Finset.mem_filter.1 hy).1⟩


theorem ax_list {k : ℕ} {F : Set (KLine V)} :
    ∀ l : List (KLine V), (∀ X ∈ l, X ∈ F ∧ ∀ T ∈ X, T.card ≤ k) → IsResKDerivation k F l
  | [], _ => .nil
  | X :: l, h => .ax (ax_list l (fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (h X List.mem_cons_self).1 (h X List.mem_cons_self).2

/-- COPY CALL: one call of a `solve`-shaped hypothesis on the copy instance derives the side line
`copyW A S B` ("some pigeon of B sits at a hole outside S") from the old instance. -/
theorem copy_call {k Bud : ℕ} (hk : 1 ≤ k) {F : Set (KLine V)} {π : List (KLine V)}
    (hπ : IsResKDerivation k F π) (A : Fin P → Finset (Fin h × KTerm V))
    (hAw : ∀ i, ∀ x ∈ A i, x.2.card ≤ k)
    (hpig : ∀ i, (A i).image Prod.snd ∈ π)
    (hhole : ∀ i j, i ≠ j → ∀ a T U, (a, T) ∈ A i → (a, U) ∈ A j →
      (T.image fun u => ({(u.1, !u.2)} : KTerm V)) ∪ (U.image fun u => ({(u.1, !u.2)} : KTerm V)) ∈ π)
    (S : Finset (Fin h)) (B : Finset (Fin P)) (e : Fin P' → Fin P × Fin d)
    (he : Function.Injective e) (heB : ∀ k, (e k).1 ∈ B) (f : Fin h → Fin d → Fin h')
    (hf : ∀ a ∈ S, ∀ a' ∈ S, ∀ c c', f a c = f a' c' → a = a' ∧ c = c')
    (hsolve : ∀ (F' : Set (KLine V)) (π' : List (KLine V)), IsResKDerivation k F' π' →
      (∀ k, (copyA A S e f k).image Prod.snd ∈ π') →
      (∀ k k', k ≠ k' → ∀ b T U, (b, T) ∈ copyA A S e f k → (b, U) ∈ copyA A S e f k' →
        (T.image fun u => ({(u.1, !u.2)} : KTerm V)) ∪ (U.image fun u => ({(u.1, !u.2)} : KTerm V)) ∈ π') →
      ∃ σ : List (KLine V), IsResKDerivation k F' σ ∧ π' ⊆ σ ∧ σ.length ≤ π'.length + Bud ∧
        (∅ : KLine V) ∈ σ) :
    ∃ (ρ : List (KLine V)) (M : ℕ), IsResKDerivation k F ρ ∧ π ⊆ ρ ∧ copyW A S B ∈ ρ ∧
      ρ.length ≤ π.length + 4 * (M + Bud) := by
  classical
  set dn : KTerm V → KLine V := fun T => T.image fun u => ({(u.1, !u.2)} : KTerm V) with hdn
  set W := copyW A S B with hW
  set L1 : Finset (KLine V) := Finset.univ.image (fun k => (copyA A S e f k).image Prod.snd)
  set L2 : Finset (KLine V) := ((Finset.univ : Finset (Fin P' × Fin P')).filter (fun p => p.1 ≠ p.2)).biUnion
    (fun p => (((copyA A S e f p.1) ×ˢ (copyA A S e f p.2)).filter (fun x => x.1.1 = x.2.1)).image
      (fun x => dn x.1.2 ∪ dn x.2.2))
  set Ls := L1 ∪ L2 with hLs
  have dnw : ∀ T : KTerm V, ∀ X ∈ dn T, X.card ≤ k := by
    intro T X hX; obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hX; simpa using hk
  have Lw : ∀ X ∈ Ls, ∀ T ∈ X, T.card ≤ k := by
    intro X hX T hT
    rcases Finset.mem_union.1 hX with hX | hX
    · obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hX
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hT
      obtain ⟨a, ha⟩ := copy_terms A S e f k' x hx
      exact hAw _ _ ha
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hX
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
      rcases Finset.mem_union.1 hT with hT | hT
      · exact dnw _ T hT
      · exact dnw _ T hT
  have hπ' : IsResKDerivation k (Ls : Set (KLine V)) Ls.toList :=
    ax_list _ (fun X hX => ⟨Finset.mem_toList.1 hX, Lw X (Finset.mem_toList.1 hX)⟩)
  obtain ⟨σ, hσ, -, hσlen, hσe⟩ := hsolve _ _ hπ'
    (fun k' => Finset.mem_toList.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    (by
      intro k1 k2 hne b T U hT hU
      refine Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(k1, k2), by simpa using hne, ?_⟩))
      exact Finset.mem_image.2 ⟨((b, T), (b, U)), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hT, hU⟩, rfl⟩, rfl⟩)
  have hWw : ∀ T ∈ W, T.card ≤ k := by
    intro T hT
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    exact hAw i x (Finset.mem_filter.1 hx).1
  obtain ⟨τ, hτ, hτm, hτlen⟩ := lift W hWw hσ
  have hG : ∀ C ∈ (· ∪ W) '' (Ls : Set (KLine V)), ∀ ρ : List (KLine V), IsResKDerivation k F ρ → π ⊆ ρ →
      ∃ ρ' : List (KLine V), IsResKDerivation k F ρ' ∧ ρ ⊆ ρ' ∧ ρ'.length ≤ ρ.length + 1 ∧ C ∈ ρ' := by
    rintro _ ⟨X, hX, rfl⟩ ρ hρ hπρ
    have hwid : ∀ T ∈ X ∪ W, T.card ≤ k := by
      intro T hT; rcases Finset.mem_union.1 hT with hT | hT
      · exact Lw X hX T hT
      · exact hWw T hT
    have : ∃ L ∈ π, L ⊆ X ∪ W := by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hX) with hX | hX
      · obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hX
        exact ⟨_, hpig (e k').1, copy_pigeon A S B e f k' (heB k')⟩
      · obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.1 hX
        obtain ⟨⟨⟨b, T⟩, ⟨b', U⟩⟩, hx, rfl⟩ := Finset.mem_image.1 hpx
        obtain ⟨hxp, hbb⟩ := Finset.mem_filter.1 hx
        obtain ⟨hT, hU⟩ := Finset.mem_product.1 hxp
        simp only at hbb; subst hbb
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
        obtain ⟨a, hii, haT, haU⟩ := copy_hole A S e he f hf hne hT hU
        exact ⟨_, hhole _ _ hii a T U haT haU, Finset.subset_union_left⟩
    obtain ⟨L, hL, hLX⟩ := this
    exact ⟨_ :: ρ, .weak hρ (hπρ hL) hLX hwid, fun x hx => List.mem_cons_of_mem _ hx, by simp,
      List.mem_cons_self⟩
  -- substitute axioms over the base π, carrying π ⊆ ρ
  have key : ∀ τ : List (KLine V), IsResKDerivation k ((· ∪ W) '' (Ls : Set (KLine V))) τ →
      ∃ ρ : List (KLine V), IsResKDerivation k F ρ ∧ π ⊆ ρ ∧ (∀ L ∈ τ, L ∈ ρ) ∧
        ρ.length ≤ π.length + 2 * τ.length := by
    intro τ hτ
    induction hτ with
    | nil => exact ⟨π, hπ, fun _ h => h, by simp, by simp⟩
    | @ax τ C _ hC _ ih =>
      obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
      obtain ⟨ρ', hρ', hsub', hlen', hC'⟩ := hG C hC ρ hρ hsub
      refine ⟨ρ', hρ', fun x hx => hsub' (hsub hx), ?_, ?_⟩
      · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
        · exact hC'
        · exact hsub' (hmem L hL)
      · simp only [List.length_cons]; omega
    | @weak τ C D _ hC hW' hw ih =>
      obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
      refine ⟨D :: ρ, .weak hρ (hmem C hC) hW' hw, fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
      · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem L hL)
      · simp only [List.length_cons]; omega
    | @andIntro τ C D R _ hC hD hR hw ih =>
      obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
      refine ⟨R :: ρ, .andIntro hρ (hmem C hC) (hmem D hD) hR hw,
        fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
      · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem L hL)
      · simp only [List.length_cons]; omega
    | @andElim τ C R _ hC hR ih =>
      obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
      refine ⟨R :: ρ, .andElim hρ (hmem C hC) hR, fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
      · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem L hL)
      · simp only [List.length_cons]; omega
    | @cut τ C D R _ hC hD hR ih =>
      obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := ih
      refine ⟨R :: ρ, .cut hρ (hmem C hC) (hmem D hD) hR, fun x hx => List.mem_cons_of_mem _ (hsub hx), ?_, ?_⟩
      · intro L hL; rcases List.mem_cons.1 hL with rfl | hL
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem L hL)
      · simp only [List.length_cons]; omega
  obtain ⟨ρ, hρ, hsub, hmem, hlen⟩ := key τ hτ
  refine ⟨ρ, Ls.toList.length, hρ, hsub, ?_, ?_⟩
  · have := hmem _ (hτm ∅ hσe); simpa using this
  · omega
end W2ResK

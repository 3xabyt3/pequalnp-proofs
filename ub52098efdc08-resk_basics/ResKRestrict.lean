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

end W2ResK

import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityResK

namespace W2ResK
open PEqualNP.ProofComplexity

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

end W2ResK

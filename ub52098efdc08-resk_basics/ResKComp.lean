import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityResK

namespace W2ResK
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V] {P h : ℕ}

/-- self-composition of a term instance, holes read as pigeons through `g`: pigeon `i` goes to
hole `b` through middle hole `a` with the term `T ∪ U`, `(a,T) ∈ A i`, `(b,U) ∈ A (g a)`. -/
def compA (A : Fin P → Finset (Fin h × KTerm V)) (g : Fin h → Fin P) (i : Fin P) :
    Finset (Fin h × KTerm V) :=
  (A i).biUnion (fun x => (A (g x.1)).image (fun y => (y.1, x.2 ∪ y.2)))

def dn (T : KTerm V) : KLine V := T.image fun u => ({(u.1, !u.2)} : KTerm V)

theorem dn_mono {T T' : KTerm V} (h : T ⊆ T') : dn T ⊆ dn T' := Finset.image_subset_image h

/-- every hole clause of the composite contains an old hole clause (g injective) -/
theorem comp_hole (A : Fin P → Finset (Fin h × KTerm V)) (g : Fin h → Fin P)
    (hg : Function.Injective g) {i j : Fin P} (hij : i ≠ j) {b : Fin h} {T U : KTerm V}
    (hT : (b, T) ∈ compA A g i) (hU : (b, U) ∈ compA A g j) :
    ∃ i' j' a T0 U0, i' ≠ j' ∧ (a, T0) ∈ A i' ∧ (a, U0) ∈ A j' ∧ dn T0 ∪ dn U0 ⊆ dn T ∪ dn U := by
  obtain ⟨⟨a, T1⟩, hx, hTx⟩ := Finset.mem_biUnion.1 hT
  obtain ⟨⟨b1, T2⟩, hy, hye⟩ := Finset.mem_image.1 hTx
  obtain ⟨⟨a', U1⟩, hx', hUx⟩ := Finset.mem_biUnion.1 hU
  obtain ⟨⟨b2, U2⟩, hy', hye'⟩ := Finset.mem_image.1 hUx
  simp only [Prod.mk.injEq] at hye hye'
  obtain ⟨rfl, rfl⟩ := hye
  obtain ⟨rfl, rfl⟩ := hye'
  by_cases haa : a = a'
  · subst haa
    exact ⟨i, j, a, T1, U1, hij, hx, hx',
      Finset.union_subset_union (dn_mono Finset.subset_union_left) (dn_mono Finset.subset_union_left)⟩
  · exact ⟨g a, g a', _, T2, U2, fun h => haa (hg h), hy, hy',
      Finset.union_subset_union (dn_mono Finset.subset_union_right) (dn_mono Finset.subset_union_right)⟩

theorem comp_width (A : Fin P → Finset (Fin h × KTerm V)) (g : Fin h → Fin P) {w : ℕ}
    (hA : ∀ i, ∀ x ∈ A i, x.2.card ≤ w) (i : Fin P) : ∀ x ∈ compA A g i, x.2.card ≤ 2 * w := by
  intro x hx
  obtain ⟨⟨a, T1⟩, hx1, hx2⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨⟨b, T2⟩, hy, rfl⟩ := Finset.mem_image.1 hx2
  have := Finset.card_union_le T1 T2
  have h1 := hA i _ hx1; have h2 := hA _ _ hy
  simp only at this h1 h2 ⊢; omega

end W2ResK

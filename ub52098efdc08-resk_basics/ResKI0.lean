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


/-- the consult's sub-instance I0: holes H0 kept; pigeon i keeps its terms at H0 (A-terms) and
reroutes each term at a hole b ∉ H0 through the reserve pigeon `iota b` into H0 (B-terms). -/
def I0 (A : Fin P → Finset (Fin h × KTerm V)) (H0 : Finset (Fin h)) (iota : Fin h → Fin P)
    (i : Fin P) : Finset (Fin h × KTerm V) :=
  (A i).filter (fun x => x.1 ∈ H0) ∪
    ((A i).filter (fun x => x.1 ∉ H0)).biUnion
      (fun x => ((A (iota x.1)).filter (fun y => y.1 ∈ H0)).image (fun y => (y.1, x.2 ∪ y.2)))

/-- every hole clause of I0 between two non-reserve pigeons contains an old hole clause -/
theorem I0_hole (A : Fin P → Finset (Fin h × KTerm V)) (H0 : Finset (Fin h)) (iota : Fin h → Fin P)
    (hinj : ∀ b b', b ∉ H0 → b' ∉ H0 → iota b = iota b' → b = b')
    {i j : Fin P} (hij : i ≠ j) (hiQ : ∀ b, b ∉ H0 → iota b ≠ i) (hjQ : ∀ b, b ∉ H0 → iota b ≠ j)
    {a : Fin h} {T U : KTerm V} (hT : (a, T) ∈ I0 A H0 iota i) (hU : (a, U) ∈ I0 A H0 iota j) :
    ∃ i' j' a' T0 U0, i' ≠ j' ∧ (a', T0) ∈ A i' ∧ (a', U0) ∈ A j' ∧ dn T0 ∪ dn U0 ⊆ dn T ∪ dn U := by
  have dl : ∀ X Y : KTerm V, dn X ⊆ dn (X ∪ Y) := fun X Y => dn_mono Finset.subset_union_left
  have dr : ∀ X Y : KTerm V, dn Y ⊆ dn (X ∪ Y) := fun X Y => dn_mono Finset.subset_union_right
  rcases Finset.mem_union.1 hT with hT | hT <;> rcases Finset.mem_union.1 hU with hU | hU
  · exact ⟨i, j, a, T, U, hij, (Finset.mem_filter.1 hT).1, (Finset.mem_filter.1 hU).1, subset_rfl⟩
  · obtain ⟨⟨b, U1⟩, hx, hxe⟩ := Finset.mem_biUnion.1 hU
    obtain ⟨⟨a2, U2⟩, hy, hye⟩ := Finset.mem_image.1 hxe
    simp only [Prod.mk.injEq] at hye; obtain ⟨rfl, rfl⟩ := hye
    obtain ⟨hxA, hb⟩ := Finset.mem_filter.1 hx
    exact ⟨i, iota b, a2, T, U2, (hiQ b hb).symm, (Finset.mem_filter.1 hT).1, (Finset.mem_filter.1 hy).1,
      Finset.union_subset_union subset_rfl (dr _ _)⟩
  · obtain ⟨⟨b, T1⟩, hx, hxe⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨⟨a2, T2⟩, hy, hye⟩ := Finset.mem_image.1 hxe
    simp only [Prod.mk.injEq] at hye; obtain ⟨rfl, rfl⟩ := hye
    obtain ⟨hxA, hb⟩ := Finset.mem_filter.1 hx
    exact ⟨iota b, j, a2, T2, U, hjQ b hb, (Finset.mem_filter.1 hy).1, (Finset.mem_filter.1 hU).1,
      Finset.union_subset_union (dr _ _) subset_rfl⟩
  · obtain ⟨⟨b, T1⟩, hx, hxe⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨⟨a2, T2⟩, hy, hye⟩ := Finset.mem_image.1 hxe
    simp only [Prod.mk.injEq] at hye; obtain ⟨rfl, rfl⟩ := hye
    obtain ⟨⟨b', U1⟩, hx', hxe'⟩ := Finset.mem_biUnion.1 hU
    obtain ⟨⟨a3, U2⟩, hy', hye'⟩ := Finset.mem_image.1 hxe'
    simp only [Prod.mk.injEq] at hye'; obtain ⟨rfl, rfl⟩ := hye'
    obtain ⟨hxA, hb⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxA', hb'⟩ := Finset.mem_filter.1 hx'
    by_cases hbb : b = b'
    · subst hbb
      exact ⟨i, j, b, T1, U1, hij, hxA, hxA', Finset.union_subset_union (dl _ _) (dl _ _)⟩
    · exact ⟨iota b, iota b', _, T2, U2, fun h => hbb (hinj b b' hb hb' h), (Finset.mem_filter.1 hy).1,
        (Finset.mem_filter.1 hy').1, Finset.union_subset_union (dr _ _) (dr _ _)⟩

end W2ResK

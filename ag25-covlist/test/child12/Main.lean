import Mathlib

theorem OG.S00000000000000000000000000000012 : let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
let T := Finset (Fin 25) × Finset (Fin 30)
let allowed := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let A : T := ({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})
let rows : Finset (Fin 25) := {1,3,7}
let B : T := (rows, Finset.univ.filter fun j => ∀ i ∈ rows, allowed i j)
let S := A.2 ∩ B.2
let C := fun X : Finset (Fin 25) => Finset.univ.filter fun j => ∀ i ∈ X, allowed i j
let R := fun k : Fin 30 => Finset.univ.filter fun i : Fin 25 => allowed i k ∧
  ¬(i ∈ A.1 ∧ k ∈ A.2) ∧ ¬(i ∈ B.1 ∧ k ∈ B.2)
let u := fun (k : Fin 30) (X : Finset (Fin 25)) =>
  if R k ⊆ X then 6 else if ∃ j ∈ S, ∀ i ∈ R k, i ∈ X ∨ allowed i j then 3 else 2
∀ D ⊆ S, D.card = 3 → (24 ∉ D ∧ 28 ∈ D) → 12 ∉ D →
  ∃ (w : Fin 25 → Fin 30 → ℕ) (b h : Fin 30 → ℕ),
    (∑ j ∈ S, h j) < (∑ k, if (R k).Nonempty then (∑ i ∈ R k, w i k) + 6*b k else 0) ∧
    ∀ j ∈ S, ∀ t : List (Finset (Fin 25)), t.length = (if j ∈ D then 2 else 3) →
      (∀ X ∈ t, S ∩ C X = {j} ∧ ∀ i, (∀ k ∈ C X, allowed i k) → i ∈ X) →
      (∀ i ∈ R j, ∃ X ∈ t, i ∈ X) →
      (t.map fun X => ∑ k ∈ C X, ((∑ i ∈ X, w i k) + u k X * b k)).sum ≤ h j := by
  sorry

import Mathlib

theorem OG.S925df6d2627bc13eb87e4f7e13b032b8 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let T := Finset (Fin 25) × Finset (Fin 30)
let allowed := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let A : T := ({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})
let rows : Finset (Fin 25) := {1,3,7}
let B : T := (rows,Finset.univ.filter fun j => ∀ i ∈ rows,allowed i j)
let S := A.2 ∩ B.2
let cols := fun X : Finset (Fin 25) => Finset.univ.filter fun j => ∀ i ∈ X,allowed i j
let I := Fin 25; let J := Fin 30; let U := Finset I
let D := fun k:J => Finset.univ.filter fun i:I => allowed i k ∧
 ¬(i∈A.1 ∧ k∈A.2) ∧ ¬(i∈B.1 ∧ k∈B.2)
let closed := fun X:U => ∀ i, (∀ k∈cols X, allowed i k) → i∈X
let u := fun (t:ℕ) (k:J) (X:U) => if D k ⊆ X then 6
 else if ∃ j∈S, ∀ i∈D k, i∈X ∨ allowed i j then t else 2
∀ d ∈ S, d = 24 →
∃ (w:I→J→ℕ) (b h:J→ℕ) (g:ℕ),
 let p := fun (t:ℕ) (X:U) => ∑ k∈cols X, ((∑ i∈X, w i k) + u t k X * b k)
 (∑ j∈S, h j) + 1*g < (∑ k, if (D k).Nonempty then (∑ i∈D k, w i k) + 6*b k else 0) ∧
 (∀ j∈S, ∀ l:List U, l.length = (if j=d then 3 else 2) →
   (∀ X∈l, S ∩ cols X = {j} ∧ closed X) → (∀ i∈D j, ∃ X∈l, i∈X) →
   (l.map (p 3)).sum ≤ h j) ∧
 ∀ X:U, X.Nonempty → closed X → p 4 X ≤ g := by
  sorry

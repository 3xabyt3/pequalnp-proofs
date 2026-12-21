import Mathlib

theorem Test.bfe9hex : let V := Finset (Fin 8)
∀ F : V → ℤ, (F {0} = 1) →
let Q := fun s : V => F s + F sᶜ
let N := (Finset.univ.filter (fun s : V => s.card = 2 ∧ ¬ (9:ℤ) ∣ Q s)).card
F ∅ = 1 → F Finset.univ = -1 →
(∀ s, F s ∣ (2:ℤ)^s.card) →
(∀ i : Fin 8, Q {i} = 0) →
(∀ i : Fin 8, F {i} = 1 ∨ F {i} = -2) →
(∀ i j : Fin 8, i ≠ j → (F {i,j},Q {i,j}) ∈
  ({(-1,-33),(-2,-18),(-4,-6),(2,-6),(-2,0),(1,0),(4,0),
    (-1,3),(2,3),(1,9),(-4,12),(4,36)} : Finset (ℤ × ℤ))) →
(∀ i : Fin 8, (∑ j ∈ Finset.univ.erase i, Q {i,j}) = 0) →
(∀ i : Fin 8, ∀ t : V, i ∉ t → Q (insert i t) = Q t + ∑ k ∈ t, Q {i,k}) →
(∀ i j : Fin 8, Q {0,1} ≤ Q {i,j}) →
Q {0,1} = -18 →
N = 12 →
let A := fun i : Fin 8 => (Finset.univ.erase i).filter fun j => ¬ (9:ℤ) ∣ Q {i,j}
let D := fun (i j : Fin 8) (s : V) =>
  F (insert i (insert j s)) - F (insert j s) - F (insert i s) + F s
(∀ i j : Fin 8, i ≠ j → ∀ s : V, s.card = 2 → i ∉ s → j ∉ s →
  (3:ℤ) ∣ D i j s - D i j ∅ - ∑ k ∈ s, (D i j {k} - D i j ∅)) →
(∀ i j : Fin 8, i ≠ j →
  (3:ℤ) ∣ (F {i,j}-1) + ∑ k ∈ ({i,j}:V)ᶜ, (F {i,j,k}-1)) →
(∃ a b : Fin 8, a ≠ b ∧ (A a).card = 6 ∧ (A b).card = 0 ∧
  A a = (Finset.univ.erase a).erase b ∧
  (∀ i, i ≠ a → i ≠ b → (A i).card = 3 ∧ a ∈ A i ∧ ((A i).erase a).card = 2) ∧
  (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)) → 
¬ (9:ℤ) ∣ Q {1,2} →
(9:ℤ) ∣ Q {0,2} →
¬ (9:ℤ) ∣ Q {1,3} →
(9:ℤ) ∣ Q {0,3} →
¬ (9:ℤ) ∣ Q {1,4} →
(9:ℤ) ∣ Q {0,4} →
¬ (9:ℤ) ∣ Q {1,5} →
(9:ℤ) ∣ Q {0,5} →
¬ (9:ℤ) ∣ Q {1,6} →
(9:ℤ) ∣ Q {0,6} →
¬ (9:ℤ) ∣ Q {1,7} →
(9:ℤ) ∣ Q {0,7} →
¬ (9:ℤ) ∣ Q {2,3} →
(9:ℤ) ∣ Q {2,4} →
(9:ℤ) ∣ Q {2,5} →
(9:ℤ) ∣ Q {2,6} →
¬ (9:ℤ) ∣ Q {2,7} →
¬ (9:ℤ) ∣ Q {3,4} →
(9:ℤ) ∣ Q {3,5} →
(9:ℤ) ∣ Q {3,6} →
(9:ℤ) ∣ Q {3,7} →
¬ (9:ℤ) ∣ Q {4,5} →
(9:ℤ) ∣ Q {4,6} →
(9:ℤ) ∣ Q {4,7} →
¬ (9:ℤ) ∣ Q {5,6} →
(9:ℤ) ∣ Q {5,7} →
¬ (9:ℤ) ∣ Q {6,7} →
False := by
  sorry

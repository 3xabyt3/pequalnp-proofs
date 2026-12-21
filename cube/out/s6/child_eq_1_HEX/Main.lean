import Mathlib

theorem OG.unit : let V := Finset (Fin 8)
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
(∀ i j : Fin 8, i < j → (¬ (9:ℤ) ∣ Q {i, j} ↔ (i, j) ∈
  ({(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 7), (3, 4), (4, 5), (5, 6), (6, 7)} : Finset (Fin 8 × Fin 8)))) → False := by
  sorry

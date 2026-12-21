import Mathlib

theorem OG.Split.S80bdde090c669788a84bff58d149b710 : (let n : ℕ := 33
let support : Finset ℕ := {0, 1, 3, 7, 8, 13, 20}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  C.card ≤ 3 →
  8 ≤ C.card + (inputs C).card) → (let n : ℕ := 33
let support : Finset ℕ := {0, 1, 3, 7, 8, 13, 20}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  (inputs C).card ≤ 3 →
  8 ≤ C.card + (inputs C).card) → (let n : ℕ := 33
let support : Finset ℕ := {0, 1, 3, 7, 8, 13, 20}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  8 ≤ C.card + (inputs C).card) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  intro C q1 q2
  by_cases hc1 : C.card ≤ 3
  · exact h1 C hc1 q1 q2
  · exact h2 C (by push_neg at hc1; exact hc1) q1 q2

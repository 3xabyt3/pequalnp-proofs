import Mathlib

theorem OG.Split.Sc9f84ea5c44c0f232fd84eb816c0ffe5 : (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 17}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  (C.card ≤ 3) →
  ((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) → (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 17}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  (C.card ≤ 3) →
  ¬((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) → (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 17}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  ¬(C.card ≤ 3) →
  ((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) → (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 17}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  ¬(C.card ≤ 3) →
  ¬((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) → (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 17}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  8 ≤ C.card + (inputs C).card) := by
  intro h1 h2 h3 h4
  intro n support inputs
  intro C q1 q2
  by_cases hc1 : C.card ≤ 3
  · by_cases hc2 : (inputs C).card ≤ 3
    · exact h1 C hc1 hc2 q1 q2
    · exact h2 C hc1 hc2 q1 q2
  · by_cases hc2 : (inputs C).card ≤ 3
    · exact h3 C hc1 hc2 q1 q2
    · exact h4 C hc1 hc2 q1 q2

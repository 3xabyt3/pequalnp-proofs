import Mathlib

theorem child0 : (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 18}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  (C.card ≤ 3) →
  ((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) := sorry

theorem child1 : (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 18}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  (C.card ≤ 3) →
  ¬((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) := sorry

theorem child2 : (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 18}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  ¬(C.card ≤ 3) →
  ((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) := sorry

theorem child3 : (let n : ℕ := 34
let support : Finset ℕ := {0, 1, 3, 7, 8, 11, 18}
let inputs := fun (C : Finset (Fin (n-1))) =>
  Finset.univ.filter (fun i : Fin n =>
    (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 →
  ¬(C.card ≤ 3) →
  ¬((inputs C).card ≤ 3) →
  8 ≤ C.card + (inputs C).card) := sorry


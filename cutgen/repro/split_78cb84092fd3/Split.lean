import Mathlib

theorem OG.Split.Sb262ed11ad40972c1387b6a287574159 : (let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (n : ℕ) (P : Fin 3 → Fin 2 → V n) (c : Fin 3) (t : V n) (k : Fin 2) =>
  ∑ i, P c k i * t i
¬ ∃ (A : L → M 2) (B : L → M 5) (x : V 2) (y : V 5)
    (P : Fin 3 → Fin 2 → V 2) (Q : Fin 3 → Fin 2 → V 5),
  (∀ i j, A (none,false) i j = 0) ∧
  fit 2 A ![1,1,0] ![1,0,0] ∧ fit 5 B ![1,1,2] ![1,1,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out 2 P c (run 2 A x w) k * out 5 Q c (run 5 B y w.reverse) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) → (let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (n : ℕ) (P : Fin 3 → Fin 2 → V n) (c : Fin 3) (t : V n) (k : Fin 2) =>
  ∑ i, P c k i * t i
¬ ∃ (A : L → M 2) (B : L → M 5) (x : V 2) (y : V 5)
    (P : Fin 3 → Fin 2 → V 2) (Q : Fin 3 → Fin 2 → V 5),
  ¬(∀ i j, A (none,false) i j = 0) ∧
  fit 2 A ![1,1,0] ![1,0,0] ∧ fit 5 B ![1,1,2] ![1,1,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out 2 P c (run 2 A x w) k * out 5 Q c (run 5 B y w.reverse) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) → (let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (n : ℕ) (P : Fin 3 → Fin 2 → V n) (c : Fin 3) (t : V n) (k : Fin 2) =>
  ∑ i, P c k i * t i
¬ ∃ (A : L → M 2) (B : L → M 5) (x : V 2) (y : V 5)
    (P : Fin 3 → Fin 2 → V 2) (Q : Fin 3 → Fin 2 → V 5),
  fit 2 A ![1,1,0] ![1,0,0] ∧ fit 5 B ![1,1,2] ![1,1,2] ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out 2 P c (run 2 A x w) k * out 5 Q c (run 5 B y w.reverse) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  rintro ⟨A, B, x, y, P, Q, q1, q2, hw⟩
  by_cases hc1 : ∀ i j, A (none,false) i j = 0
  · exact h1 ⟨A, B, x, y, P, Q, hc1, q1, q2, fun w a0 hl => hw w a0⟩
  · exact h2 ⟨A, B, x, y, P, Q, hc1, q1, q2, fun w a0 hl => hw w a0⟩

import Mathlib

theorem OG.Split.S07d8280d08d06bdca0ed8fcf204fd489 : (let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
let d := fun (A : L → M) (x : V) => Matrix.det (fun i j : Fin 3 => ∑ k : Fin 3, A (some j,false) i k * x k)
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false) ∧
  fit A ![2,1,0] ![2,1,0] ∧ fit B ![0,1,2] ![0,1,2] ∧
  (∀ i j, A (none,false) i j = 0) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ d A x ≠ 0 ∧ d B y ≠ 0) → (let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
let d := fun (A : L → M) (x : V) => Matrix.det (fun i j : Fin 3 => ∑ k : Fin 3, A (some j,false) i k * x k)
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false) ∧
  fit A ![2,1,0] ![2,1,0] ∧ fit B ![0,1,2] ![0,1,2] ∧
  ¬(∀ i j, A (none,false) i j = 0) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ d A x ≠ 0 ∧ d B y ≠ 0) → (let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
let d := fun (A : L → M) (x : V) => Matrix.det (fun i j : Fin 3 => ∑ k : Fin 3, A (some j,false) i k * x k)
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  A (none,true) ≠ A (none,false) ∧ B (none,true) ≠ B (none,false) ∧
  fit A ![2,1,0] ![2,1,0] ∧ fit B ![0,1,2] ![0,1,2] ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ d A x ≠ 0 ∧ d B y ≠ 0) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  rintro ⟨A, B, x, y, P, Q, q1, q2, q3, q4, hw, q6, q7⟩
  by_cases hc1 : ∀ i j, A (none,false) i j = 0
  · exact h1 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, hc1, fun w a0 hl => hw w a0 (by omega), q6, q7⟩
  · exact h2 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, hc1, fun w a0 hl => hw w a0 (by omega), q6, q7⟩

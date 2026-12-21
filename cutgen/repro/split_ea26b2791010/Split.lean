import Mathlib

theorem OG.Split.S910ab5279e059d51dd5077dcd9693f79 : (let I := Fin 3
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
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  ¬ A (none,false) = 0 ∧ fit A ![1,1,1] ![1,1,1] ∧ fit B ![1,1,1] ![0,0,0] ∧
  (∀ i : I, (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) →
    ¬ (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run B t (List.replicate 3 (some i, false)) = d • y)) ∧
  (∃ (i : I) (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) ∧ ¬ (∃ (i : I) (t : V) (d : ℤ), d ≠ 0 ∧ run B t (List.replicate 3 (some i, false)) = d • y) ∧
  (∃ i : I, (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) ∧
    (∀ u v j k, run B u (List.replicate 3 (some i, false)) j * run B v (List.replicate 3 (some i, false)) k = run B u (List.replicate 3 (some i, false)) k * run B v (List.replicate 3 (some i, false)) j) ∧
    ¬(∀ j k, run B y (List.replicate 1 (some i, false)) j * run B y (List.replicate 2 (some i, false)) k = run B y (List.replicate 1 (some i, false)) k * run B y (List.replicate 2 (some i, false)) j)) ∧
  (∀ i j, B (none,false) i j = 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    (w.length ≤ 3 ∨ ¬ (∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) → (let I := Fin 3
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
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  ¬ A (none,false) = 0 ∧ fit A ![1,1,1] ![1,1,1] ∧ fit B ![1,1,1] ![0,0,0] ∧
  (∀ i : I, (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) →
    ¬ (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run B t (List.replicate 3 (some i, false)) = d • y)) ∧
  (∃ (i : I) (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) ∧ ¬ (∃ (i : I) (t : V) (d : ℤ), d ≠ 0 ∧ run B t (List.replicate 3 (some i, false)) = d • y) ∧
  (∃ i : I, (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) ∧
    (∀ u v j k, run B u (List.replicate 3 (some i, false)) j * run B v (List.replicate 3 (some i, false)) k = run B u (List.replicate 3 (some i, false)) k * run B v (List.replicate 3 (some i, false)) j) ∧
    ¬(∀ j k, run B y (List.replicate 1 (some i, false)) j * run B y (List.replicate 2 (some i, false)) k = run B y (List.replicate 1 (some i, false)) k * run B y (List.replicate 2 (some i, false)) j)) ∧
  (∃ i j, B (none,false) i j ≠ 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    (w.length ≤ 3 ∨ ¬ (∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) → (let I := Fin 3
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
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  ¬ A (none,false) = 0 ∧ fit A ![1,1,1] ![1,1,1] ∧ fit B ![1,1,1] ![0,0,0] ∧
  (∀ i : I, (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) →
    ¬ (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run B t (List.replicate 3 (some i, false)) = d • y)) ∧
  (∃ (i : I) (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) ∧ ¬ (∃ (i : I) (t : V) (d : ℤ), d ≠ 0 ∧ run B t (List.replicate 3 (some i, false)) = d • y) ∧
  (∃ i : I, (∃ (t : V) (d : ℤ), d ≠ 0 ∧ run A t (List.replicate 3 (some i, false)) = d • x) ∧
    (∀ u v j k, run B u (List.replicate 3 (some i, false)) j * run B v (List.replicate 3 (some i, false)) k = run B u (List.replicate 3 (some i, false)) k * run B v (List.replicate 3 (some i, false)) j) ∧
    ¬(∀ j k, run B y (List.replicate 1 (some i, false)) j * run B y (List.replicate 2 (some i, false)) k = run B y (List.replicate 1 (some i, false)) k * run B y (List.replicate 2 (some i, false)) j)) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 17 → ∀ c : Fin 3,
    (w.length ≤ 3 ∨ ¬ (∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  rintro ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, hw⟩
  by_cases hc1 : ∀ i j, B (none,false) i j = 0
  · exact h1 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, hc1, fun w a0 hl => hw w a0 (by omega)⟩
  · exact h2 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, (by push_neg at hc1; exact hc1), fun w a0 hl => hw w a0 (by omega)⟩

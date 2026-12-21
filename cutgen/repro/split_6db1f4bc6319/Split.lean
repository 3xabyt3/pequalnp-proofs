import Mathlib

theorem OG.Split.S2b5c2b04c5d6871690768fcb464bf65e : (let I := Fin 3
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
let Indep := fun (u v : V) => ∀ s t : ℤ, (∀ i, s * u i + t * v i = 0) → s = 0 ∧ t = 0
let insert := fun (l r : List L) (e : L) => l ++ (e :: r)
∀ (A B : L → M) (x y : V) (C : Fin 3 → M),
  A (none, true) ≠ A (none, false) → B (none, true) ≠ B (none, false) →
  fit A ![2,1,0] ![2,1,0] → fit B ![0,1,2] ![0,0,2] →
  ((∀ i j, A (none,false) i j = 0)) →
  ((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) →
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
  (∀ l r : List L, l.length + r.length ≤ 2 →
    (∀ e ∈ l ++ r, e.1.isSome = true ∧ e.2 = true) →
    Indep (run A x (insert l r (none, false))) (run A x (insert l r (some 0, false))) ∧
    Indep (run B y (insert l r (none, false)).reverse) (run B y (insert l r (some 2, false)).reverse)) → False) → (let I := Fin 3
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
let Indep := fun (u v : V) => ∀ s t : ℤ, (∀ i, s * u i + t * v i = 0) → s = 0 ∧ t = 0
let insert := fun (l r : List L) (e : L) => l ++ (e :: r)
∀ (A B : L → M) (x y : V) (C : Fin 3 → M),
  A (none, true) ≠ A (none, false) → B (none, true) ≠ B (none, false) →
  fit A ![2,1,0] ![2,1,0] → fit B ![0,1,2] ![0,0,2] →
  ((∀ i j, A (none,false) i j = 0)) →
  ¬((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) →
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
  (∀ l r : List L, l.length + r.length ≤ 2 →
    (∀ e ∈ l ++ r, e.1.isSome = true ∧ e.2 = true) →
    Indep (run A x (insert l r (none, false))) (run A x (insert l r (some 0, false))) ∧
    Indep (run B y (insert l r (none, false)).reverse) (run B y (insert l r (some 2, false)).reverse)) → False) → (let I := Fin 3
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
let Indep := fun (u v : V) => ∀ s t : ℤ, (∀ i, s * u i + t * v i = 0) → s = 0 ∧ t = 0
let insert := fun (l r : List L) (e : L) => l ++ (e :: r)
∀ (A B : L → M) (x y : V) (C : Fin 3 → M),
  A (none, true) ≠ A (none, false) → B (none, true) ≠ B (none, false) →
  fit A ![2,1,0] ![2,1,0] → fit B ![0,1,2] ![0,0,2] →
  ¬((∀ i j, A (none,false) i j = 0)) →
  ((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) →
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
  (∀ l r : List L, l.length + r.length ≤ 2 →
    (∀ e ∈ l ++ r, e.1.isSome = true ∧ e.2 = true) →
    Indep (run A x (insert l r (none, false))) (run A x (insert l r (some 0, false))) ∧
    Indep (run B y (insert l r (none, false)).reverse) (run B y (insert l r (some 2, false)).reverse)) → False) → (let I := Fin 3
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
let Indep := fun (u v : V) => ∀ s t : ℤ, (∀ i, s * u i + t * v i = 0) → s = 0 ∧ t = 0
let insert := fun (l r : List L) (e : L) => l ++ (e :: r)
∀ (A B : L → M) (x y : V) (C : Fin 3 → M),
  A (none, true) ≠ A (none, false) → B (none, true) ≠ B (none, false) →
  fit A ![2,1,0] ![2,1,0] → fit B ![0,1,2] ![0,0,2] →
  ¬((∀ i j, A (none,false) i j = 0)) →
  ¬((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) →
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
  (∀ l r : List L, l.length + r.length ≤ 2 →
    (∀ e ∈ l ++ r, e.1.isSome = true ∧ e.2 = true) →
    Indep (run A x (insert l r (none, false))) (run A x (insert l r (some 0, false))) ∧
    Indep (run B y (insert l r (none, false)).reverse) (run B y (insert l r (some 2, false)).reverse)) → False) → (let I := Fin 3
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
let Indep := fun (u v : V) => ∀ s t : ℤ, (∀ i, s * u i + t * v i = 0) → s = 0 ∧ t = 0
let insert := fun (l r : List L) (e : L) => l ++ (e :: r)
∀ (A B : L → M) (x y : V) (C : Fin 3 → M),
  A (none, true) ≠ A (none, false) → B (none, true) ≠ B (none, false) →
  fit A ![2,1,0] ![2,1,0] → fit B ![0,1,2] ![0,0,2] →
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
  (∀ l r : List L, l.length + r.length ≤ 2 →
    (∀ e ∈ l ++ r, e.1.isSome = true ∧ e.2 = true) →
    Indep (run A x (insert l r (none, false))) (run A x (insert l r (some 0, false))) ∧
    Indep (run B y (insert l r (none, false)).reverse) (run B y (insert l r (some 2, false)).reverse)) → False) := by
  intro h1 h2 h3 h4
  intro I V M L fit run Indep insert
  intro q1 q2 q3 q4 q5 q6
  by_cases hc1 : (∀ i j, A (none,false) i j = 0)
  · by_cases hc2 : (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    · exact h1 hc1 hc2 q1 q2 q3 q4 q5 q6
    · exact h2 hc1 hc2 q1 q2 q3 q4 q5 q6
  · by_cases hc2 : (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 2 → ∀ c : Fin 3,
    ((∑ i : I, ∑ j : I, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    · exact h3 hc1 hc2 q1 q2 q3 q4 q5 q6
    · exact h4 hc1 hc2 q1 q2 q3 q4 q5 q6

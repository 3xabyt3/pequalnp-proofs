import Mathlib

theorem child0 : (let I := Fin 3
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
  fit A ![2,1,1] ![2,1,1] ∧ fit B ![0,1,1] ![0,0,0] ∧
  ((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (clean → score ≠ 0))) ∧
  ((∃ i j, A (none,true) i j ≠ A (none,false) i j)) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)) ∧
  ∃ i j, A (none,true) i j ≠ A (none,false) i j) := sorry

theorem child1 : (let I := Fin 3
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
  fit A ![2,1,1] ![2,1,1] ∧ fit B ![0,1,1] ![0,0,0] ∧
  ((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (clean → score ≠ 0))) ∧
  ¬((∃ i j, A (none,true) i j ≠ A (none,false) i j)) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)) ∧
  ∃ i j, A (none,true) i j ≠ A (none,false) i j) := sorry

theorem child2 : (let I := Fin 3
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
  fit A ![2,1,1] ![2,1,1] ∧ fit B ![0,1,1] ![0,0,0] ∧
  ¬((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (clean → score ≠ 0))) ∧
  ((∃ i j, A (none,true) i j ≠ A (none,false) i j)) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)) ∧
  ∃ i j, A (none,true) i j ≠ A (none,false) i j) := sorry

theorem child3 : (let I := Fin 3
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
  fit A ![2,1,1] ![2,1,1] ∧ fit B ![0,1,1] ![0,0,0] ∧
  ¬((∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (clean → score ≠ 0))) ∧
  ¬((∃ i j, A (none,true) i j ≠ A (none,false) i j)) ∧
  (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)) ∧
  ∃ i j, A (none,true) i j ≠ A (none,false) i j) := sorry


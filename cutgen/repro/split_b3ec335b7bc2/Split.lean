import Mathlib

theorem OG.Split.Sca014d169bba5ba42eb1dd07005b2430 : (let I := Fin 3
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
∀ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  ((∀ i j, B (none,false) i j = 0)) →
  fit A ![2,1,1] ![2,1,0] → fit B ![0,1,1] ![0,0,1] →
  B (none,true) ≠ B (none,false) →
  let R : L := (some 0,false)
  let F : L := (none,false)
  let f := run A x [F,R]
  let g := run A x [R,F]
  let r := run A x [R,R]
(∀ a b c : ℤ, a • f + b • g + c • r = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
  ¬ (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ ∃ (l r : L) (d : Bool), w = [l, (none,d), r] ∨ w = [l, (some 0,d), r]) → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) → (let I := Fin 3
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
∀ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  (¬ (∀ i j, B (none,false) i j = 0)) →
  fit A ![2,1,1] ![2,1,0] → fit B ![0,1,1] ![0,0,1] →
  B (none,true) ≠ B (none,false) →
  let R : L := (some 0,false)
  let F : L := (none,false)
  let f := run A x [F,R]
  let g := run A x [R,F]
  let r := run A x [R,R]
(∀ a b c : ℤ, a • f + b • g + c • r = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
  ¬ (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ ∃ (l r : L) (d : Bool), w = [l, (none,d), r] ∨ w = [l, (some 0,d), r]) → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) → (let I := Fin 3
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
∀ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![2,1,1] ![2,1,0] → fit B ![0,1,1] ![0,0,1] →
  B (none,true) ≠ B (none,false) →
  let R : L := (some 0,false)
  let F : L := (none,false)
  let f := run A x [F,R]
  let g := run A x [R,F]
  let r := run A x [R,R]
(∀ a b c : ℤ, a • f + b • g + c • r = 0 → a = 0 ∧ b = 0 ∧ c = 0) →
  ¬ (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → (w.length ≤ 2 ∨ ∃ (l r : L) (d : Bool), w = [l, (none,d), r] ∨ w = [l, (some 0,d), r]) → ∀ c : Fin 3,
    ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  intro q1 q2 q3
  by_cases hc1 : (∀ i j, B (none,false) i j = 0)
  · exact h1 hc1 q1 q2 q3
  · exact h2 (by push_neg at hc1; exact hc1) q1 q2 q3

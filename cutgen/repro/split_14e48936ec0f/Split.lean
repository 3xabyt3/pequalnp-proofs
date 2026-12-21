import Mathlib

theorem OG.Split.S0bdbc8b9de0e71a191b868d5412fa40c : (let I := Fin 3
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
  ((∀ i j, A (none,false) i j = 0)) ∧
  fit A ![1,1,1] ![1,1,0] ∧ fit B ![1,1,1] ![1,0,0] ∧
  (let W := fun (T : L → M) (z : V) =>
    (∀ i : I, let S := T (some i,true)
              ∃ a b c d : I, S a c * S b d ≠ S a d * S b c) ∧
    ∀ m n : ℤ, m • run T z [(none,true)] = n • run T z [(none,false)] → m = 0
   W A x ∧ W B y) ∧
  (let d := fun (T : L → M) (i : I) (b : Bool) => (Matrix.of (T (some i,b))).det
   let D := fun i => d A i true ≠ 0 ∧ d B i true ≠ 0
   let K := fun i => d A i false = 0 ∧ d B i false = 0
   (∀ i, D i) ∧ ∀ i, K i) ∧
  (let test := fun (A B : L → M) =>
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
      let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)
   let e := fun (T : L → M) (k : I) (u t : I → V) (f : I → Bool) (l : L) =>
    if l = (some 1,false) ∧ f 1 = true then fun i j => u 1 i * t 1 j
    else if l = (some k,false) ∧ f k = true then fun i j => u k i * t k j else T l
   test A B ∧ ∃ a b p q, ∀ f, test (e A 2 a b f) (e B 0 p q f))) → (let I := Fin 3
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
  (¬(∀ i j, A (none,false) i j = 0)) ∧
  fit A ![1,1,1] ![1,1,0] ∧ fit B ![1,1,1] ![1,0,0] ∧
  (let W := fun (T : L → M) (z : V) =>
    (∀ i : I, let S := T (some i,true)
              ∃ a b c d : I, S a c * S b d ≠ S a d * S b c) ∧
    ∀ m n : ℤ, m • run T z [(none,true)] = n • run T z [(none,false)] → m = 0
   W A x ∧ W B y) ∧
  (let d := fun (T : L → M) (i : I) (b : Bool) => (Matrix.of (T (some i,b))).det
   let D := fun i => d A i true ≠ 0 ∧ d B i true ≠ 0
   let K := fun i => d A i false = 0 ∧ d B i false = 0
   (∀ i, D i) ∧ ∀ i, K i) ∧
  (let test := fun (A B : L → M) =>
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
      let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)
   let e := fun (T : L → M) (k : I) (u t : I → V) (f : I → Bool) (l : L) =>
    if l = (some 1,false) ∧ f 1 = true then fun i j => u 1 i * t 1 j
    else if l = (some k,false) ∧ f k = true then fun i j => u k i * t k j else T l
   test A B ∧ ∃ a b p q, ∀ f, test (e A 2 a b f) (e B 0 p q f))) → (let I := Fin 3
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
  fit A ![1,1,1] ![1,1,0] ∧ fit B ![1,1,1] ![1,0,0] ∧
  (let W := fun (T : L → M) (z : V) =>
    (∀ i : I, let S := T (some i,true)
              ∃ a b c d : I, S a c * S b d ≠ S a d * S b c) ∧
    ∀ m n : ℤ, m • run T z [(none,true)] = n • run T z [(none,false)] → m = 0
   W A x ∧ W B y) ∧
  (let d := fun (T : L → M) (i : I) (b : Bool) => (Matrix.of (T (some i,b))).det
   let D := fun i => d A i true ≠ 0 ∧ d B i true ≠ 0
   let K := fun i => d A i false = 0 ∧ d B i false = 0
   (∀ i, D i) ∧ ∀ i, K i) ∧
  (let test := fun (A B : L → M) =>
    ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
      let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
      let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
      (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)
   let e := fun (T : L → M) (k : I) (u t : I → V) (f : I → Bool) (l : L) =>
    if l = (some 1,false) ∧ f 1 = true then fun i j => u 1 i * t 1 j
    else if l = (some k,false) ∧ f k = true then fun i j => u k i * t k j else T l
   test A B ∧ ∃ a b p q, ∀ f, test (e A 2 a b f) (e B 0 p q f))) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  rintro ⟨q1, q2, q3, q4, q5⟩
  by_cases hc1 : (∀ i j, A (none,false) i j = 0)
  · exact h1 ⟨hc1, q1, q2, q3, q4, q5⟩
  · exact h2 ⟨(by push_neg at hc1; exact hc1), q1, q2, q3, q4, q5⟩

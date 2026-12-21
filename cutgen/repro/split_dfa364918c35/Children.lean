import Mathlib

theorem child0 : (let I := Fin 3
let V := I → ℤ
let M := Matrix I I ℤ
let L := Option I × Bool
let fit := fun (A : L → M) (p s : I → Bool) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
    ∃ (a b : V) (h : ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + a i * b j ∧
      A (some c,true) i j = A (some c,false) i j +
        (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  (∀ i j, A (none,false) i j = 0) ∧
  fit A ![true,true,false] ![true,false,true] ∧ fit B ![false,false,true] ![true,true,true] ∧
  (A (none,true)).det = 0 ∧ (B (none,true)).det = 0 ∧ (A (none,true)).mulVec x ≠ (A (none,false)).mulVec x ∧ (B (none,true)).mulVec y ≠ (B (none,false)).mulVec y ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : I,
    let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
    (¬ ok → z = 0) ∧ (ok → z ≠ 0)) := sorry

theorem child1 : (let I := Fin 3
let V := I → ℤ
let M := Matrix I I ℤ
let L := Option I × Bool
let fit := fun (A : L → M) (p s : I → Bool) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
    ∃ (a b : V) (h : ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + a i * b j ∧
      A (some c,true) i j = A (some c,false) i j +
        (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  ¬(∀ i j, A (none,false) i j = 0) ∧
  fit A ![true,true,false] ![true,false,true] ∧ fit B ![false,false,true] ![true,true,true] ∧
  (A (none,true)).det = 0 ∧ (B (none,true)).det = 0 ∧ (A (none,true)).mulVec x ≠ (A (none,false)).mulVec x ∧ (B (none,true)).mulVec y ≠ (B (none,false)).mulVec y ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : I,
    let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
    (¬ ok → z = 0) ∧ (ok → z ≠ 0)) := sorry


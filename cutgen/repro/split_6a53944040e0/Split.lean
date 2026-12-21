import Mathlib

theorem OG.Split.S5856868da822bee5ee05a2a39c24f5c8 : (let I := Fin 3
let V := I → ℤ
let M := Matrix I I ℤ
let L := Option I × Bool
let N : L := (none,false)
let J : L := (none,true)
let D := fun i : I => (some i,true)
let K := fun i : I => (some i,false)
let fit := fun (A : L → M) (r p : I → ℕ) =>
  ∃ u v : V, (∀ i j, A J i j = A N i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (K c) i j = A N i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (D c) i j = A (K c) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (z : V) (w : List L) => w.foldl (fun x e => (A e).mulVec x) z
let R := fun S : M => ∀ a b c d, S a c * S b d = S a d * S b c
let W := fun (A : L → M) (z : V) =>
  (∀ i, let S := A (D i); ∃ a b c d, S a c * S b d ≠ S a d * S b c) ∧ ∀ m n : ℤ, m • run A z [J] = n • run A z [N] → m = 0
let loss := fun (A : L → M) i j =>
  let E := fun k => (A (D k)).map (Int.castRingHom ℚ)
  ∃ z, (E i).mulVec z ≠ 0 ∧ (E i).mulVec ((E j).mulVec ((E i).mulVec z)) = 0
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![2,1,1] ![2,0,0] ∧ fit B ![0,1,1] ![0,0,0] ∧
  W A x ∧ W B y ∧
  (let F := fun i => (A (D i)).det ≠ 0 ∧ (B (D i)).det ≠ 0
   let S := fun (T : L → M) i => (T (K i)).det = 0
   let Z := fun (T : L → M) i => (T (D i)).det = 0
   (∀ i, S A i ∨ S B i) ∧ (∀ i, F i → S A i ∧ S B i) ∧ ∃ i, Z A i ∧ Z B i) ∧
  (∀ i j, (R (A (D j) * A (D i)) → run A x [N,D i,D j] = 0) ∧
    (R (B (D i) * B (D j)) → run A x [D i,D j,N] = 0)) ∧
  (∀ i, ∃ j, loss A i j ∨ loss B i j) ∧
  (∀ i j, A N i j = 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : I,
    let H := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let Z := ∑ k : Fin 2, (dotProduct (P c k) (run A x w)) * (dotProduct (Q c k) (run B y w.reverse))
    (¬H → Z = 0) ∧ (H → Z ≠ 0)) → (let I := Fin 3
let V := I → ℤ
let M := Matrix I I ℤ
let L := Option I × Bool
let N : L := (none,false)
let J : L := (none,true)
let D := fun i : I => (some i,true)
let K := fun i : I => (some i,false)
let fit := fun (A : L → M) (r p : I → ℕ) =>
  ∃ u v : V, (∀ i j, A J i j = A N i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (K c) i j = A N i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (D c) i j = A (K c) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (z : V) (w : List L) => w.foldl (fun x e => (A e).mulVec x) z
let R := fun S : M => ∀ a b c d, S a c * S b d = S a d * S b c
let W := fun (A : L → M) (z : V) =>
  (∀ i, let S := A (D i); ∃ a b c d, S a c * S b d ≠ S a d * S b c) ∧ ∀ m n : ℤ, m • run A z [J] = n • run A z [N] → m = 0
let loss := fun (A : L → M) i j =>
  let E := fun k => (A (D k)).map (Int.castRingHom ℚ)
  ∃ z, (E i).mulVec z ≠ 0 ∧ (E i).mulVec ((E j).mulVec ((E i).mulVec z)) = 0
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![2,1,1] ![2,0,0] ∧ fit B ![0,1,1] ![0,0,0] ∧
  W A x ∧ W B y ∧
  (let F := fun i => (A (D i)).det ≠ 0 ∧ (B (D i)).det ≠ 0
   let S := fun (T : L → M) i => (T (K i)).det = 0
   let Z := fun (T : L → M) i => (T (D i)).det = 0
   (∀ i, S A i ∨ S B i) ∧ (∀ i, F i → S A i ∧ S B i) ∧ ∃ i, Z A i ∧ Z B i) ∧
  (∀ i j, (R (A (D j) * A (D i)) → run A x [N,D i,D j] = 0) ∧
    (R (B (D i) * B (D j)) → run A x [D i,D j,N] = 0)) ∧
  (∀ i, ∃ j, loss A i j ∨ loss B i j) ∧
  (∃ i j, A N i j ≠ 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : I,
    let H := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let Z := ∑ k : Fin 2, (dotProduct (P c k) (run A x w)) * (dotProduct (Q c k) (run B y w.reverse))
    (¬H → Z = 0) ∧ (H → Z ≠ 0)) → (let I := Fin 3
let V := I → ℤ
let M := Matrix I I ℤ
let L := Option I × Bool
let N : L := (none,false)
let J : L := (none,true)
let D := fun i : I => (some i,true)
let K := fun i : I => (some i,false)
let fit := fun (A : L → M) (r p : I → ℕ) =>
  ∃ u v : V, (∀ i j, A J i j = A N i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (K c) i j = A N i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (D c) i j = A (K c) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (z : V) (w : List L) => w.foldl (fun x e => (A e).mulVec x) z
let R := fun S : M => ∀ a b c d, S a c * S b d = S a d * S b c
let W := fun (A : L → M) (z : V) =>
  (∀ i, let S := A (D i); ∃ a b c d, S a c * S b d ≠ S a d * S b c) ∧ ∀ m n : ℤ, m • run A z [J] = n • run A z [N] → m = 0
let loss := fun (A : L → M) i j =>
  let E := fun k => (A (D k)).map (Int.castRingHom ℚ)
  ∃ z, (E i).mulVec z ≠ 0 ∧ (E i).mulVec ((E j).mulVec ((E i).mulVec z)) = 0
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![2,1,1] ![2,0,0] ∧ fit B ![0,1,1] ![0,0,0] ∧
  W A x ∧ W B y ∧
  (let F := fun i => (A (D i)).det ≠ 0 ∧ (B (D i)).det ≠ 0
   let S := fun (T : L → M) i => (T (K i)).det = 0
   let Z := fun (T : L → M) i => (T (D i)).det = 0
   (∀ i, S A i ∨ S B i) ∧ (∀ i, F i → S A i ∧ S B i) ∧ ∃ i, Z A i ∧ Z B i) ∧
  (∀ i j, (R (A (D j) * A (D i)) → run A x [N,D i,D j] = 0) ∧
    (R (B (D i) * B (D j)) → run A x [D i,D j,N] = 0)) ∧
  (∀ i, ∃ j, loss A i j ∨ loss B i j) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    let H := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let Z := ∑ k : Fin 2, (dotProduct (P c k) (run A x w)) * (dotProduct (Q c k) (run B y w.reverse))
    (¬H → Z = 0) ∧ (w.length ≤ 3 → H → Z ≠ 0)) := by
  intro h1 h2
  intro I V M L N J D K fit run R W loss
  rintro ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, hw⟩
  by_cases hc1 : ∀ i j, A N i j = 0
  · refine h1 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, hc1, ?_⟩
    intro w a0 hl
    have h := hw w a0
    first
    | exact h
    | (intro c; exact ⟨(h c).1, fun hg => (h c).2 (by omega) hg⟩)
    | (intro c; exact ⟨(h c).1, (h c).2 (by omega)⟩)
    | (intro c; exact (h c).2 (by omega))
    | (intros; simp_all)
  · refine h2 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, (by push_neg at hc1; exact hc1), ?_⟩
    intro w a0 hl
    have h := hw w a0
    first
    | exact h
    | (intro c; exact ⟨(h c).1, fun hg => (h c).2 (by omega) hg⟩)
    | (intro c; exact ⟨(h c).1, (h c).2 (by omega)⟩)
    | (intro c; exact (h c).2 (by omega))
    | (intros; simp_all)

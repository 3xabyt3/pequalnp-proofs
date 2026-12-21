import Mathlib

theorem OG.Split.S3043cda13037c86df223599cfe3735ac : (let I := Fin 3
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
let W := fun (A : L → M) (z : V) =>
  (∀ i, let S := A (D i); ∃ a b c d, S a c * S b d ≠ S a d * S b c) ∧ ∀ m n : ℤ, m • run A z [J] = n • run A z [N] → m = 0
let F := fun (T : L → M) i => (T (D i)).det ≠ 0
let R := fun (T : L → M) i j =>
  let E := fun k => (T (D k)).map (Int.castRingHom ℚ)
  ∃ l r, E j * E i = Matrix.vecMulVec l r
let H := fun (T : L → M) =>
  let V := (T (K 2)).map (Int.castRingHom ℚ)
  ∃ l r, V * V = Matrix.vecMulVec l r
let S := fun (T : L → M) i => (T (K i)).det = 0
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![1,1,1] ![1,0,0] ∧ fit B ![1,1,1] ![0,1,0] ∧
  W A x ∧ W B y ∧
  (∀ i, S A i ∨ S B i) ∧ (∀ i, F A i ∧ F B i → S A i ∧ S B i) ∧
  (∀ i j, F B i → F B j → ¬ R A i j) ∧ (∀ i j, F A i → F A j → ¬ R B i j) ∧
  (∀ i j, R A i j → ¬ R B j i) ∧
  (∀ i, ¬ R A i i) ∧ (∀ i, ¬ R B i i) ∧
  ((∀ i, F A i ∧ F B i) ∧ (H A ∨ H B)) ∧
  (∀ i j, A (none,false) i j = 0) ∧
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
let W := fun (A : L → M) (z : V) =>
  (∀ i, let S := A (D i); ∃ a b c d, S a c * S b d ≠ S a d * S b c) ∧ ∀ m n : ℤ, m • run A z [J] = n • run A z [N] → m = 0
let F := fun (T : L → M) i => (T (D i)).det ≠ 0
let R := fun (T : L → M) i j =>
  let E := fun k => (T (D k)).map (Int.castRingHom ℚ)
  ∃ l r, E j * E i = Matrix.vecMulVec l r
let H := fun (T : L → M) =>
  let V := (T (K 2)).map (Int.castRingHom ℚ)
  ∃ l r, V * V = Matrix.vecMulVec l r
let S := fun (T : L → M) i => (T (K i)).det = 0
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![1,1,1] ![1,0,0] ∧ fit B ![1,1,1] ![0,1,0] ∧
  W A x ∧ W B y ∧
  (∀ i, S A i ∨ S B i) ∧ (∀ i, F A i ∧ F B i → S A i ∧ S B i) ∧
  (∀ i j, F B i → F B j → ¬ R A i j) ∧ (∀ i j, F A i → F A j → ¬ R B i j) ∧
  (∀ i j, R A i j → ¬ R B j i) ∧
  (∀ i, ¬ R A i i) ∧ (∀ i, ¬ R B i i) ∧
  ((∀ i, F A i ∧ F B i) ∧ (H A ∨ H B)) ∧
  ¬(∀ i j, A (none,false) i j = 0) ∧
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
let W := fun (A : L → M) (z : V) =>
  (∀ i, let S := A (D i); ∃ a b c d, S a c * S b d ≠ S a d * S b c) ∧ ∀ m n : ℤ, m • run A z [J] = n • run A z [N] → m = 0
let F := fun (T : L → M) i => (T (D i)).det ≠ 0
let R := fun (T : L → M) i j =>
  let E := fun k => (T (D k)).map (Int.castRingHom ℚ)
  ∃ l r, E j * E i = Matrix.vecMulVec l r
let H := fun (T : L → M) =>
  let V := (T (K 2)).map (Int.castRingHom ℚ)
  ∃ l r, V * V = Matrix.vecMulVec l r
let S := fun (T : L → M) i => (T (K i)).det = 0
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![1,1,1] ![1,0,0] ∧ fit B ![1,1,1] ![0,1,0] ∧
  W A x ∧ W B y ∧
  (∀ i, S A i ∨ S B i) ∧ (∀ i, F A i ∧ F B i → S A i ∧ S B i) ∧
  (∀ i j, F B i → F B j → ¬ R A i j) ∧ (∀ i j, F A i → F A j → ¬ R B i j) ∧
  (∀ i j, R A i j → ¬ R B j i) ∧
  (∀ i, ¬ R A i i) ∧ (∀ i, ¬ R B i i) ∧
  ((∀ i, F A i ∧ F B i) ∧ (H A ∨ H B)) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    let H := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let Z := ∑ k : Fin 2, (dotProduct (P c k) (run A x w)) * (dotProduct (Q c k) (run B y w.reverse))
    (¬H → Z = 0) ∧ (w.length ≤ 3 → H → Z ≠ 0)) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  rintro ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, ⟨q12, q13⟩, hw⟩
  by_cases hc1 : ∀ i j, A (none,false) i j = 0
  · refine h1 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, ⟨q12, q13⟩, hc1, ?_⟩
    intro w a0 hl
    have h := hw w a0
    first
    | exact h
    | (intro c; exact ⟨(h c).1, fun hg => (h c).2 (by omega) hg⟩)
    | (intro c; exact ⟨(h c).1, (h c).2 (by omega)⟩)
    | (intro c; exact (h c).2 (by omega))
    | (intros; simp_all)
  · refine h2 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, ⟨q12, q13⟩, hc1, ?_⟩
    intro w a0 hl
    have h := hw w a0
    first
    | exact h
    | (intro c; exact ⟨(h c).1, fun hg => (h c).2 (by omega) hg⟩)
    | (intro c; exact ⟨(h c).1, (h c).2 (by omega)⟩)
    | (intro c; exact (h c).2 (by omega))
    | (intros; simp_all)

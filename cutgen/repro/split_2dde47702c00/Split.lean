import Mathlib

theorem OG.Split.S584b15b41d85effe75460821faf685a1 : (let I := Fin 3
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
  fit A ![true,true,false] ![true,false,true] ∧ fit B ![false,false,true] ![true,false,true] ∧
  (∀ c : I, (A (some c,false)).det = 0 ∨ (B (some c,false)).det = 0) ∧
  (A (some 1,false)).det = 0 ∧
  (let stable := fun (D : M) (t : V) => ∃ (n : ℤ) (z : V), n ≠ 0 ∧ (D ^ 3).mulVec z = n • t
let F := A (some 1,false)
let G := B (some 1,false)
(∀ (c d : I) (u v : List L), c ≠ d →
    ((u ++ v).filter fun e => e.1.isNone).length ≤ 1 → (u ++ v).length ≤ 3 →
    (∀ e ∈ u ++ v, e.2 = true ∨ e.1 = some d) →
    stable (A (some c,false)) (run A x u) →
    ¬ stable (B (some c,false)) (run B y v.reverse)) ∧ (stable F x ∧ ¬ stable G y ∧ G.det = 0)) ∧
  (∀ i j, A (none,false) i j = 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : I,
    let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
    (¬ ok → z = 0) ∧ (ok → z ≠ 0)) → (let I := Fin 3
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
  fit A ![true,true,false] ![true,false,true] ∧ fit B ![false,false,true] ![true,false,true] ∧
  (∀ c : I, (A (some c,false)).det = 0 ∨ (B (some c,false)).det = 0) ∧
  (A (some 1,false)).det = 0 ∧
  (let stable := fun (D : M) (t : V) => ∃ (n : ℤ) (z : V), n ≠ 0 ∧ (D ^ 3).mulVec z = n • t
let F := A (some 1,false)
let G := B (some 1,false)
(∀ (c d : I) (u v : List L), c ≠ d →
    ((u ++ v).filter fun e => e.1.isNone).length ≤ 1 → (u ++ v).length ≤ 3 →
    (∀ e ∈ u ++ v, e.2 = true ∨ e.1 = some d) →
    stable (A (some c,false)) (run A x u) →
    ¬ stable (B (some c,false)) (run B y v.reverse)) ∧ (stable F x ∧ ¬ stable G y ∧ G.det = 0)) ∧
  ¬(∀ i j, A (none,false) i j = 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : I,
    let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
    (¬ ok → z = 0) ∧ (ok → z ≠ 0)) → (let I := Fin 3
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
  fit A ![true,true,false] ![true,false,true] ∧ fit B ![false,false,true] ![true,false,true] ∧
  (∀ c : I, (A (some c,false)).det = 0 ∨ (B (some c,false)).det = 0) ∧
  (A (some 1,false)).det = 0 ∧
  (let stable := fun (D : M) (t : V) => ∃ (n : ℤ) (z : V), n ≠ 0 ∧ (D ^ 3).mulVec z = n • t
let F := A (some 1,false)
let G := B (some 1,false)
(∀ (c d : I) (u v : List L), c ≠ d →
    ((u ++ v).filter fun e => e.1.isNone).length ≤ 1 → (u ++ v).length ≤ 3 →
    (∀ e ∈ u ++ v, e.2 = true ∨ e.1 = some d) →
    stable (A (some c,false)) (run A x u) →
    ¬ stable (B (some c,false)) (run B y v.reverse)) ∧ (stable F x ∧ ¬ stable G y ∧ G.det = 0)) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : I,
    let ok := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
    (¬ ok → z = 0) ∧ (w.length ≤ 3 → ok → z ≠ 0)) := by
  intro h1 h2
  dsimp only at h1 h2 ⊢
  rintro ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, hw⟩
  by_cases hc1 : ∀ i j, A (none,false) i j = 0
  · refine h1 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, hc1, ?_⟩
    intro w a0 hl
    have h := hw w a0
    first
    | exact h
    | (intro c; exact ⟨(h c).1, fun hg => (h c).2 (by omega) hg⟩)
    | (intro c; exact ⟨(h c).1, (h c).2 (by omega)⟩)
    | (intro c; exact (h c).2 (by omega))
    | (intros; simp_all)
  · refine h2 ⟨A, B, x, y, P, Q, q1, q2, q3, q4, q5, hc1, ?_⟩
    intro w a0 hl
    have h := hw w a0
    first
    | exact h
    | (intro c; exact ⟨(h c).1, fun hg => (h c).2 (by omega) hg⟩)
    | (intro c; exact ⟨(h c).1, (h c).2 (by omega)⟩)
    | (intro c; exact (h c).2 (by omega))
    | (intros; simp_all)

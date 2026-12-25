import Mathlib

open Matrix in
theorem ded3_kernel
    (A B : Option (Fin 3) × Bool → Fin 3 → Fin 3 → ℤ) (x y : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (m c : Fin 3) (hcm : c ≠ m)
    (hw : ∀ w : List (Option (Fin 3) × Bool), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ c : Fin 3,
      ((∑ i : Fin 3, ∑ j : Fin 3, C c i j *
          w.foldl (fun t e i => ∑ j, A e i j * t j) x i *
          w.reverse.foldl (fun t e i => ∑ j, B e i j * t j) y j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (W : Fin 3 × Fin 3 → List (Option (Fin 3) × Bool))
    (hW : ∀ p, (∀ e ∈ W p, e.2 = true ∧ e.1.isSome) ∧ (W p).length ≤ 2)
    (hk : ∃ i j, ∑ l, A (some m, false) l i * C c l j ≠ 0) :
    Matrix.det (Matrix.of fun p q : Fin 3 × Fin 3 =>
      (W p).foldl (fun t e i => ∑ j, A e i j * t j) x q.1 *
      (W p).reverse.foldl (fun t e i => ∑ j, B e i j * t j)
        ([(some m, false)].foldl (fun t e i => ∑ j, B e i j * t j) y) q.2) = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  obtain ⟨i0, j0, h0⟩ := hk
  refine ⟨fun q => ∑ l, A (some m, false) l q.1 * C c l q.2, fun h => h0 (by
    have := congrFun h (i0, j0); simpa using this), ?_⟩
  funext p
  obtain ⟨hWe, hWl⟩ := hW p
  have hz := hw (W p ++ [(some m, false)]) ?_ ?_ c
  · have hnot : ¬ ∀ e ∈ W p ++ [(some m, false)], e.2 = true ∨ e.1 = some c := by
      intro h
      rcases h (some m, false) (by simp) with h1 | h1
      · simp at h1
      · exact hcm (Option.some_injective _ h1).symm
    have hzero := not_not.mp (mt hz.1 hnot)
    rw [List.foldl_append, List.reverse_append] at hzero
    simp only [List.reverse_singleton, List.singleton_append, List.foldl_cons, List.foldl_nil] at hzero
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type,
      List.foldl_cons, List.foldl_nil]
    rw [← hzero]
    generalize List.foldl (fun t e i => ∑ j, A e i j * t j) x (W p) = a
    generalize List.foldl (fun t e i => ∑ j, B e i j * t j) (fun i => ∑ j, B (some m, false) i j * y j) (W p).reverse = b
    simp only [Fin.sum_univ_three]
    ring
  · have : (W p).filter (fun e => e.1.isNone) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have h2 := (hWe e he).2
      rcases e with ⟨o, b⟩
      cases o <;> simp_all
    simp [List.filter_append, this]
  · simp; omega

open Matrix in
theorem ded3_kernel_left
    (A B : Option (Fin 3) × Bool → Fin 3 → Fin 3 → ℤ) (x y : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (m c : Fin 3) (hcm : c ≠ m)
    (hw : ∀ w : List (Option (Fin 3) × Bool), (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 →
      ∀ c : Fin 3,
      ((∑ i : Fin 3, ∑ j : Fin 3, C c i j *
          w.foldl (fun t e i => ∑ j, A e i j * t j) x i *
          w.reverse.foldl (fun t e i => ∑ j, B e i j * t j) y j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (W : Fin 3 × Fin 3 → List (Option (Fin 3) × Bool))
    (hW : ∀ p, (∀ e ∈ W p, e.2 = true ∧ e.1.isSome) ∧ (W p).length ≤ 2)
    (hk : ∃ i j, ∑ l, C c i l * B (some m, false) l j ≠ 0) :
    Matrix.det (Matrix.of fun p q : Fin 3 × Fin 3 =>
      (W p).foldl (fun t e i => ∑ j, A e i j * t j)
        ([(some m, false)].foldl (fun t e i => ∑ j, A e i j * t j) x) q.1 *
      (W p).reverse.foldl (fun t e i => ∑ j, B e i j * t j) y q.2) = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  obtain ⟨i0, j0, h0⟩ := hk
  refine ⟨fun q => ∑ l, C c q.1 l * B (some m, false) l q.2, fun h => h0 (by
    have := congrFun h (i0, j0); simpa using this), ?_⟩
  funext p
  obtain ⟨hWe, hWl⟩ := hW p
  have hz := hw ((some m, false) :: W p) ?_ ?_ c
  · have hnot : ¬ ∀ e ∈ (some m, false) :: W p, e.2 = true ∨ e.1 = some c := by
      intro h
      rcases h (some m, false) (by simp) with h1 | h1
      · simp at h1
      · exact hcm (Option.some_injective _ h1).symm
    have hzero := not_not.mp (mt hz.1 hnot)
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at hzero
    simp only [mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type,
      List.foldl_cons, List.foldl_nil]
    rw [← hzero]
    generalize List.foldl (fun t e i => ∑ j, A e i j * t j) (fun i => ∑ j, A (some m, false) i j * x j) (W p) = a
    generalize List.foldl (fun t e i => ∑ j, B e i j * t j) y (W p).reverse = b
    simp only [Fin.sum_univ_three]
    ring
  · have : (W p).filter (fun e => e.1.isNone) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have h2 := (hWe e he).2
      rcases e with ⟨o, b⟩
      cases o <;> simp_all
    simp [List.filter_cons, this]
  · simp; omega

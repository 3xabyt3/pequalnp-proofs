import Mathlib

namespace PermRank

/-- parity brick: on S_3 one product term is never ±sgn (field with 2 ≠ 0) -/
theorem one_term_S3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (e : K) (he0 : e ≠ 0) (c : K)
    (S : Fin 3 → Fin 3 → K) :
    ¬ ∀ σ : Equiv.Perm (Fin 3), c * ∏ i, S i (σ i) = e * (Equiv.Perm.sign σ : K) := by
  intro h
  have h0 := h 1
  have h1 := h (finRotate 3)
  have h2' := h (finRotate 3 * finRotate 3)
  have t1 := h (Equiv.swap 0 1)
  have t2 := h (Equiv.swap 0 2)
  have t3 := h (Equiv.swap 1 2)
  simp only [Fin.prod_univ_three] at h0 h1 h2' t1 t2 t3
  have s1 : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  have s2 : Equiv.Perm.sign (finRotate 3 * finRotate 3) = 1 := by decide
  have s3 : ∀ a b : Fin 3, a ≠ b → Equiv.Perm.sign (Equiv.swap a b) = -1 := fun a b hab => Equiv.Perm.sign_swap hab
  rw [s1] at h1; rw [s2] at h2'
  rw [s3 0 1 (by decide)] at t1; rw [s3 0 2 (by decide)] at t2; rw [s3 1 2 (by decide)] at t3
  have r1 : (finRotate 3) 0 = 1 ∧ (finRotate 3) 1 = 2 ∧ (finRotate 3) 2 = 0 := by decide
  have r2 : (finRotate 3 * finRotate 3) 0 = 2 ∧ (finRotate 3 * finRotate 3) 1 = 0 ∧ (finRotate 3 * finRotate 3) 2 = 1 := by decide
  simp only [r1.1, r1.2.1, r1.2.2, r2.1, r2.2.1, r2.2.2, Equiv.Perm.one_apply, Equiv.Perm.sign_one,
    Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1 h2' t1 t2 t3
  have e02 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have e12 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have e20 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  rw [e02] at t1; rw [e12] at t2; rw [e20] at t3
  have key : (c * (S 0 0 * S 1 1 * S 2 2)) * (c * (S 0 1 * S 1 2 * S 2 0)) * (c * (S 0 2 * S 1 0 * S 2 1))
      = (c * (S 0 1 * S 1 0 * S 2 2)) * (c * (S 0 2 * S 1 1 * S 2 0)) * (c * (S 0 0 * S 1 2 * S 2 1)) := by ring
  rw [h0, h1, h2', t1, t2, t3] at key
  push_cast at key
  have he : e ^ 3 * 2 = 0 := by linear_combination key
  rcases mul_eq_zero.mp he with he | he
  · exact he0 (pow_eq_zero_iff (by norm_num) |>.mp he)
  · exact h2 he

/-- coset brick: an R-term identity for sgn on S_(n+1) restricts on the coset σ 0 = p to an R-term identity for
± sgn on S_n, with weights c r * S r 0 p and matrices T r i j = S r i.succ ((swap 0 p) j.succ) -/
theorem restrict_row0 {K : Type*} [Field K] {n R : ℕ} (c : Fin R → K) (S : Fin R → Fin (n+1) → Fin (n+1) → K)
    (h : ∀ σ : Equiv.Perm (Fin (n+1)), (∑ r, c r * ∏ i, S r i (σ i)) = (Equiv.Perm.sign σ : K)) (p : Fin (n+1)) :
    ∀ τ : Equiv.Perm (Fin n), (∑ r, (c r * S r 0 p) * ∏ i : Fin n, S r i.succ (Equiv.swap 0 p (τ i).succ))
      = (if p = 0 then 1 else -1) * (Equiv.Perm.sign τ : K) := by
  intro τ
  have h' := h (Equiv.Perm.decomposeFin.symm (p, τ))
  rw [Equiv.Perm.decomposeFin.symm_sign] at h'
  simp only [Fin.prod_univ_succ (n := n), Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ] at h'
  convert h' using 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · split_ifs <;> push_cast <;> simp

/-- row relabel brick: an identity for S gives one for S' r a b = S r (π a) b with weights c r * sign π -/
theorem relabel_rows {K : Type*} [Field K] {m R : ℕ} (c : Fin R → K) (S : Fin R → Fin m → Fin m → K)
    (h : ∀ σ : Equiv.Perm (Fin m), (∑ r, c r * ∏ i, S r i (σ i)) = (Equiv.Perm.sign σ : K))
    (π : Equiv.Perm (Fin m)) :
    ∀ σ : Equiv.Perm (Fin m), (∑ r, (c r * (Equiv.Perm.sign π : K)) * ∏ i, S r (π i) (σ i))
      = (Equiv.Perm.sign σ : K) := by
  intro σ
  have h' := h (σ * π⁻¹)
  have re : ∀ r, ∏ i, S r (π i) (σ i) = ∏ i, S r i ((σ * π⁻¹) i) := by
    intro r
    rw [← Equiv.prod_comp π (fun i => S r i ((σ * π⁻¹) i))]
    simp [Equiv.Perm.mul_apply]
  calc (∑ r, (c r * (Equiv.Perm.sign π : K)) * ∏ i, S r (π i) (σ i))
      = (∑ r, c r * ∏ i, S r i ((σ * π⁻¹) i)) * (Equiv.Perm.sign π : K) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_; rw [re r]; ring
    _ = (Equiv.Perm.sign σ : K) := by
        rw [h', map_mul, Equiv.Perm.sign_inv]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hp | hp <;> simp [hp]

end PermRank

import Mathlib

theorem OG.Split.S1932d7923c63cbede59830f5511f0ce7 : (¬ ∃ (c : Fin 3 → ZMod 11) (S : Fin 3 → Fin 5 → Fin 5 → ZMod 11), (∀ σ : Equiv.Perm (Fin 5), (∑ r : Fin 3, c r * ∏ i : Fin 5, S r i (σ i)) = (Equiv.Perm.sign σ : ZMod 11)) ∧ ∃ r i j, S r i j = 0) → (¬ ∃ (d : Fin 3 → ZMod 11) (T : Fin 3 → Fin 4 → Fin 4 → ZMod 11), (∀ τ : Equiv.Perm (Fin 4), (∑ r : Fin 3, d r * ∏ i : Fin 4, T r i (τ i)) = (Equiv.Perm.sign τ : ZMod 11)) ∧ ∀ r i j, T r i j ≠ 0) → (¬ ∃ (c : Fin 3 → ZMod 11) (S : Fin 3 → Fin 5 → Fin 5 → ZMod 11), ∀ σ : Equiv.Perm (Fin 5), (∑ r : Fin 3, c r * ∏ i : Fin 5, S r i (σ i)) = (Equiv.Perm.sign σ : ZMod 11)) := by
  rintro h1 h2 ⟨c, S, h⟩
  by_cases hz : ∃ r i j, S r i j = 0
  · exact h1 ⟨c, S, h, hz⟩
  · push Not at hz
    refine h2 ⟨fun r => c r * S r 0 0, fun r i j => S r i.succ j.succ, ?_, fun r i j => hz r i.succ j.succ⟩
    intro τ
    have h' := h (Equiv.Perm.decomposeFin.symm (0, τ))
    rw [Equiv.Perm.decomposeFin.symm_sign] at h'
    simp only [Fin.prod_univ_succ (n := 4), Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, ite_true, one_mul] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

import Mathlib

theorem ratio_core (a b h : ℕ) (hb : a + 1 ≤ b) (hh : a < h) : a * b ≤ (b - 1) * h := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : a + 1 ≤ h := hh
  calc a * (c + 1) ≤ c * (a + 1) := by nlinarith
    _ ≤ c * h := Nat.mul_le_mul_left _ this

/-- ratio arithmetic behind the obstruction: for t ≤ l, 1 ≤ l and h > 2^t holes,
2^(4l) ≤ (2^(4l-t) - 1) * h, i.e. ceil(2^(4l)/h) ≤ 2^(4l-t) - 1. -/
theorem ratio_load (l t h : ℕ) (hl : 1 ≤ l) (ht : t ≤ l) (hh : 2 ^ t < h) :
    2 ^ (4 * l) ≤ (2 ^ (4 * l - t) - 1) * h := by
  have e : 2 ^ (4 * l) = 2 ^ t * 2 ^ (4 * l - t) := by rw [← pow_add]; congr 1; omega
  have hb : 2 ^ (t + 1) ≤ 2 ^ (4 * l - t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have h3 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rw [e]
  exact ratio_core _ _ _ (by omega) hh

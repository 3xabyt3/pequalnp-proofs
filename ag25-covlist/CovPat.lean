
/-!
# covlist: bit-pattern part (monotone pattern table, cover checks)
-/

namespace AG25L

/-- every bit of `a` is a bit of `b` -/
def bsub (a b : ℕ) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

/-- field `q` (width `vb`) of the packed table `Vt` -/
def Vf (Vt vb q : ℕ) : ℕ := (Vt >>> (q * vb)) % 2 ^ vb

/-- single-bit monotonicity of a pattern table on `2^12` patterns -/
def monoChk (V : ℕ → ℕ) : Bool :=
  (List.range (2 ^ 12)).all fun q => (List.range 12).all fun k => Nat.ble (V (q ||| 2 ^ k)) (V q)

lemma mono_step {V : ℕ → ℕ} (h : monoChk V = true) {q k : ℕ} (hq : q < 2 ^ 12) (hk : k < 12) :
    V (q ||| 2 ^ k) ≤ V q := by
  unfold monoChk at h
  rw [List.all_eq_true] at h
  have h1 := h q (List.mem_range.2 hq)
  rw [List.all_eq_true] at h1
  exact Nat.le_of_ble_eq_true (h1 k (List.mem_range.2 hk))

lemma chain_eq (a p d : ℕ) : a ||| (p &&& (2 ^ (d + 1) - 1)) =
    (a ||| (p &&& (2 ^ d - 1))) ||| (if p.testBit d then 2 ^ d else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hpd : p.testBit d
  · rw [if_pos hpd]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    rcases lt_trichotomy i d with h | h | h
    · have h1 : i < d + 1 := by omega
      have h2 : d ≠ i := by omega
      simp [h, h1, h2]
    · subst h; simp [hpd]
    · have h1 : ¬ i < d + 1 := by omega
      have h2 : ¬ i < d := by omega
      have h3 : d ≠ i := by omega
      simp [h1, h2, h3]
  · rw [if_neg hpd, Nat.or_zero]
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rcases lt_trichotomy i d with h | h | h
    · have h1 : i < d + 1 := by omega
      simp [h, h1]
    · subst h; simp [hpd]
    · have h1 : ¬ i < d + 1 := by omega
      have h2 : ¬ i < d := by omega
      simp [h1, h2]

lemma bsub_lt {a p : ℕ} (hp : p < 2 ^ 12) (hs : bsub a p) : a < 2 ^ 12 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases ha : a.testBit i
  · rfl
  · have := hs i ha
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hi))] at this
    exact absurd this (by simp)

/-- monotone table: a sub-pattern has a larger value -/
lemma mono_le {V : ℕ → ℕ} (h : monoChk V = true) {a p : ℕ} (hp : p < 2 ^ 12)
    (hs : bsub a p) : V p ≤ V a := by
  have ha := bsub_lt hp hs
  have key : ∀ d, d ≤ 12 → V (a ||| (p &&& (2 ^ d - 1))) ≤ V a := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [chain_eq]
      have hlt : a ||| (p &&& (2 ^ d - 1)) < 2 ^ 12 :=
        Nat.or_lt_two_pow ha (lt_of_le_of_lt Nat.and_le_left hp)
      by_cases hb : p.testBit d
      · rw [if_pos hb]; exact le_trans (mono_step h hlt (by omega)) (ih (by omega))
      · rw [if_neg hb, Nat.or_zero]; exact ih (by omega)
  have h12 := key 12 le_rfl
  have hap : a ||| (p &&& (2 ^ 12 - 1)) = p := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 12
    · have hsi := hs i
      cases hpa : a.testBit i <;> cases hpp : p.testBit i <;> simp_all
    · have hi' : 12 ≤ i := by omega
      have h1 : p.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) hi'))
      have h2 : a.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi'))
      simp [h1, h2]
  rwa [hap] at h12

lemma bsub_or_two_pow {a p n : ℕ} (hs : bsub a p) (hn : p.testBit n = true) :
    bsub (a ||| 2 ^ n) p := by
  intro i hi
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | hi
  · exact hs i hi
  · exact hi ▸ hn

lemma lt_or_two_pow {a n : ℕ} (ha : a < 2 ^ 12) (hn : n < 12) : a ||| 2 ^ n < 2 ^ 12 :=
  Nat.or_lt_two_pow ha (Nat.pow_lt_pow_right (by norm_num) hn)

/-! ### two-piece and three-piece cover checks -/

def good2 (V : ℕ → ℕ) (H a b : ℕ) : Bool :=
  Nat.beq (V a) 0 || Nat.beq (V b) 0 || Nat.ble (V a + V b) H

def good3 (V : ℕ → ℕ) (H a b c : ℕ) : Bool :=
  Nat.beq (V a) 0 || Nat.beq (V b) 0 || Nat.beq (V c) 0 || Nat.ble (V a + V b + V c) H

/-- `tri2 V H n a b`: every extension of the pieces `a, b` by the bits below `n` is good -/
def tri2 (V : ℕ → ℕ) (H : ℕ) : ℕ → ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun a b => good2 V H a b)
    (fun n ih a b => cond (good2 V H a b) true (ih (a ||| 2 ^ n) b && ih a (b ||| 2 ^ n)))

def tri3 (V : ℕ → ℕ) (H : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → Bool) (fun a b c => good3 V H a b c)
    (fun n ih a b c => cond (good3 V H a b c) true
      (ih (a ||| 2 ^ n) b c && ih a (b ||| 2 ^ n) c && ih a b (c ||| 2 ^ n)))

lemma good2_mono {V : ℕ → ℕ} (hm : monoChk V = true) {H a b p q : ℕ}
    (hp : p < 2 ^ 12) (hq : q < 2 ^ 12) (ha : bsub a p) (hb : bsub b q)
    (h : good2 V H a b = true) : good2 V H p q = true := by
  have h1 := mono_le hm hp ha
  have h2 := mono_le hm hq hb
  simp only [good2, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h ⊢
  omega

lemma good3_mono {V : ℕ → ℕ} (hm : monoChk V = true) {H a b c p q r : ℕ}
    (hp : p < 2 ^ 12) (hq : q < 2 ^ 12) (hr : r < 2 ^ 12) (ha : bsub a p) (hb : bsub b q)
    (hc : bsub c r) (h : good3 V H a b c = true) : good3 V H p q r = true := by
  have h1 := mono_le hm hp ha
  have h2 := mono_le hm hq hb
  have h3 := mono_le hm hr hc
  simp only [good3, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h ⊢
  omega

lemma tri2_sound {V : ℕ → ℕ} (hm : monoChk V = true) (H : ℕ) : ∀ n, n ≤ 12 → ∀ a b,
    tri2 V H n a b = true → ∀ p q, p < 2 ^ 12 → q < 2 ^ 12 → bsub a p → bsub b q →
    (∀ i < n, p.testBit i = true ∨ q.testBit i = true) → good2 V H p q = true := by
  intro n
  induction n with
  | zero =>
    intro _ a b h p q hp hq ha hb _
    exact good2_mono hm hp hq ha hb h
  | succ n ih =>
    intro hn a b h p q hp hq ha hb hcov
    change cond (good2 V H a b) true (tri2 V H n (a ||| 2 ^ n) b && tri2 V H n a (b ||| 2 ^ n)) = true at h
    cases hg : good2 V H a b
    · rw [hg] at h
      simp only [cond_false, Bool.and_eq_true] at h
      have hc' : ∀ i < n, p.testBit i = true ∨ q.testBit i = true := fun i hi => hcov i (by omega)
      rcases hcov n (by omega) with hpn | hqn
      · exact ih (by omega) _ _ h.1 p q hp hq (bsub_or_two_pow ha hpn) hb hc'
      · exact ih (by omega) _ _ h.2 p q hp hq ha (bsub_or_two_pow hb hqn) hc'
    · exact good2_mono hm hp hq ha hb hg

lemma tri3_sound {V : ℕ → ℕ} (hm : monoChk V = true) (H : ℕ) : ∀ n, n ≤ 12 → ∀ a b c,
    tri3 V H n a b c = true → ∀ p q r, p < 2 ^ 12 → q < 2 ^ 12 → r < 2 ^ 12 →
    bsub a p → bsub b q → bsub c r →
    (∀ i < n, p.testBit i = true ∨ q.testBit i = true ∨ r.testBit i = true) →
    good3 V H p q r = true := by
  intro n
  induction n with
  | zero =>
    intro _ a b c h p q r hp hq hr ha hb hc _
    exact good3_mono hm hp hq hr ha hb hc h
  | succ n ih =>
    intro hn a b c h p q r hp hq hr ha hb hc hcov
    change cond (good3 V H a b c) true (tri3 V H n (a ||| 2 ^ n) b c &&
      tri3 V H n a (b ||| 2 ^ n) c && tri3 V H n a b (c ||| 2 ^ n)) = true at h
    cases hg : good3 V H a b c
    · rw [hg] at h
      simp only [cond_false, Bool.and_eq_true] at h
      have hc' : ∀ i < n, p.testBit i = true ∨ q.testBit i = true ∨ r.testBit i = true :=
        fun i hi => hcov i (by omega)
      rcases hcov n (by omega) with hpn | hqn | hrn
      · exact ih (by omega) _ _ _ h.1.1 p q r hp hq hr (bsub_or_two_pow ha hpn) hb hc hc'
      · exact ih (by omega) _ _ _ h.1.2 p q r hp hq hr ha (bsub_or_two_pow hb hqn) hc hc'
      · exact ih (by omega) _ _ _ h.2 p q r hp hq hr ha hb (bsub_or_two_pow hc hrn) hc'
    · exact good3_mono hm hp hq hr ha hb hc hg

lemma bsub_zero (p : ℕ) : bsub 0 p := by intro i h; simp at h

/-- two closed sets whose patterns cover the 12 bits: values add up to at most `H` -/
lemma cover2 {V : ℕ → ℕ} (hm : monoChk V = true) {H : ℕ} (ht : tri2 V H 12 0 0 = true)
    {p q x y : ℕ} (hp : p < 2 ^ 12) (hq : q < 2 ^ 12) (hx : x < V p) (hy : y < V q)
    (hcov : ∀ i < 12, p.testBit i = true ∨ q.testBit i = true) : x + y + 2 ≤ H := by
  have := tri2_sound hm H 12 le_rfl 0 0 ht p q hp hq (bsub_zero p) (bsub_zero q) hcov
  simp only [good2, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at this
  omega

lemma cover3 {V : ℕ → ℕ} (hm : monoChk V = true) {H : ℕ} (ht : tri3 V H 12 0 0 0 = true)
    {p q r x y z : ℕ} (hp : p < 2 ^ 12) (hq : q < 2 ^ 12) (hr : r < 2 ^ 12)
    (hx : x < V p) (hy : y < V q) (hz : z < V r)
    (hcov : ∀ i < 12, p.testBit i = true ∨ q.testBit i = true ∨ r.testBit i = true) :
    x + y + z + 3 ≤ H := by
  have := tri3_sound hm H 12 le_rfl 0 0 0 ht p q r hp hq hr (bsub_zero p) (bsub_zero q)
    (bsub_zero r) hcov
  simp only [good3, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at this
  omega

/-! ### the pattern of a row set -/

/-- bit `n` = `l[n] ∈ V` -/
def patR (V : Finset (Fin 25)) : List (Fin 25) → ℕ
  | [] => 0
  | r :: l => Nat.bit (decide (r ∈ V)) (patR V l)

lemma patR_testBit (V : Finset (Fin 25)) : ∀ (l : List (Fin 25)) (n : ℕ),
    (patR V l).testBit n = true ↔ ∃ h : n < l.length, l[n] ∈ V
  | [], n => by simp [patR]
  | r :: l, 0 => by simp [patR, Nat.testBit_bit_zero]
  | r :: l, n + 1 => by
    rw [patR, Nat.testBit_bit_succ, patR_testBit V l n]
    simp

lemma patR_lt (V : Finset (Fin 25)) : ∀ l : List (Fin 25), patR V l < 2 ^ l.length
  | [] => by simp [patR]
  | r :: l => by
    rw [patR, List.length_cons, Nat.bit_lt_two_pow_succ_iff]
    exact patR_lt V l

lemma patR_mono {V W : Finset (Fin 25)} (h : V ⊆ W) (l : List (Fin 25)) :
    bsub (patR V l) (patR W l) := by
  intro i hi
  rw [patR_testBit] at hi ⊢
  obtain ⟨h1, h2⟩ := hi
  exact ⟨h1, h h2⟩

lemma patR_inter (A B : Finset (Fin 25)) : ∀ l : List (Fin 25),
    patR (A ∩ B) l = patR A l &&& patR B l
  | [] => by simp [patR]
  | r :: l => by
    rw [patR, patR, patR, Nat.land_bit, patR_inter A B l]
    congr 1
    simp [Finset.mem_inter]

end AG25L

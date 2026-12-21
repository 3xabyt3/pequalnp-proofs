/-! ### SWAR form of the search (appended after Fee869Lib + Fee869Glue; gen.py --form swar, the default)

`pickR` is `pick` with kernel primitives (`Nat.add/land/beq`, `Bool.rec`) and the bit value `bb = 2 ^ b`
passed in; `pickR_eq` ties it to `pick`.  Measured 2026-12-21 (work/notes/T1_ROLLOUT_2026-12-21.md):
1.9x (idx 65) to 2.6x (idx 582) faster kernel check than the base form, same axioms. -/

namespace Fee869

/-- `pick` with the bit value `bb = 2 ^ b` passed in -/
def pickR (bb Z : ℕ) : List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → ℕ → Bool → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => (List (ℕ × ℕ) → Bool) → ℕ → Bool → Bool)
    (fun k _ _ => k [])
    (fun s _ ih k pP pb =>
      @Bool.rec (fun _ => Bool) (ih (fun l => k (s :: l)) s.1 false) true
        (@Bool.rec (fun _ => Bool)
          (@Bool.rec (fun _ => Bool) (ih (fun l => k ((Nat.add s.1 bb, Nat.land s.2 Z) :: l)) s.1 true) false
            (Nat.beq s.1 pP))
          (ih (fun l => k ((Nat.add s.1 bb, Nat.land s.2 Z) :: l)) s.1 true) pb))

theorem pickR_eq (b Z : ℕ) : ∀ (sl : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → Bool) (pP : ℕ) (pb : Bool),
    pickR (Nat.pow 2 b) Z sl k pP pb = pick b Z sl k pP pb
  | [], _, _, _ => rfl
  | s :: sl, k, pP, pb => by
    show @Bool.rec (fun _ => Bool) (pickR (Nat.pow 2 b) Z sl (fun l => k (s :: l)) s.1 false) true
        (@Bool.rec (fun _ => Bool)
          (@Bool.rec (fun _ => Bool)
            (pickR (Nat.pow 2 b) Z sl (fun l => k ((Nat.add s.1 (Nat.pow 2 b), Nat.land s.2 Z) :: l)) s.1 true)
            false (Nat.beq s.1 pP))
          (pickR (Nat.pow 2 b) Z sl (fun l => k ((Nat.add s.1 (Nat.pow 2 b), Nat.land s.2 Z) :: l)) s.1 true) pb) =
      or (and (not (and (Nat.beq s.1 pP) (not pb)))
              (pick b Z sl (fun l => k ((s.1 + 2 ^ b, s.2 &&& Z) :: l)) s.1 true))
         (pick b Z sl (fun l => k (s :: l)) s.1 false)
    rw [pickR_eq b Z sl, pickR_eq b Z sl]
    cases pb <;> cases Nat.beq s.1 pP <;> rfl

end Fee869

/-! #### SWAR row checks (uses `pickR` / `pickR_eq` above)

`searchS` = `searchR` with the row checks done for all rows at once.  Row `r` owns the 32-bit field `r`
of a word.  `covS` builds the word whose field `r` is `covr r sl`: the row mask `P` of a slot is spread to
bit `32 r` by one multiplication (`(P &&& (2^n-1)) * Σ 2^(31 r)`, masked by `Σ 2^(32 r)`) and multiplied by
the slot's columns `C`.  `NP` (field `r` = `Nf r` for the rows already placed) is carried down the search.
`checkS` is then one `xor/and` (uncovered needs per row) and one `x &&& (x + 2^31 - 1) = 0` test (at most
one bit per field; no borrow crosses a field because every field is `< 2^31`).
`checkS_eq`, `searchS_eq`: equal to `check` / `search` (with `done = dl Nf m (n - m)`), given `n ≤ 31`,
`Nf r < 2^31` and slot columns `< 2^32`. -/

namespace Fee869

/-- `n` fields of width `w`; field `j` = `f j` -/
def pkF (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ w * pkF w (fun j => f (j + 1)) n + f 0

def covS (Ms Sp Mk : ℕ) : List (ℕ × ℕ) → ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ) 0
    (fun s _ ih => Nat.lor ih (Nat.mul s.2 (Nat.land (Nat.mul (Nat.land s.1 Ms) Sp) Mk)))

def goodS (Gl U : ℕ) : Bool := Nat.beq (Nat.land U (Nat.add U Gl)) 0

def checkS (Ms Sp Mk Gl : ℕ) (sl : List (ℕ × ℕ)) (NP : ℕ) : Bool :=
  goodS Gl (Nat.xor NP (Nat.land NP (covS Ms Sp Mk sl)))

def searchS (Ms Sp Mk Gl : ℕ) (Zf Nf : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool :=
  @Nat.rec (fun _ => ℕ → List (ℕ × ℕ) → Bool)
    (fun _ _ => true)
    (fun b ih NP sl =>
      pickR (Nat.pow 2 b) (Zf b) sl
        (fun sl' => @Bool.rec (fun _ => Bool) false
          (ih (Nat.add (Nat.mul (Nf b) (Nat.pow 2 (Nat.mul 32 b))) NP) sl')
          (checkS Ms Sp Mk Gl sl' (Nat.add (Nat.mul (Nf b) (Nat.pow 2 (Nat.mul 32 b))) NP)))
        0 true)

/-- the rows `m, m+1, …, m+k-1` with their needs (the `done` list of `search`) -/
def dl (Nf : ℕ → ℕ) (m : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => (m, Nf m) :: dl Nf (m + 1) k

/-- field `r` of `NP` at level `m` -/
def Nv (Nf : ℕ → ℕ) (m r : ℕ) : ℕ := if m ≤ r then Nf r else 0

/-! #### packed words -/

lemma pkF_congr (w : ℕ) {f g : ℕ → ℕ} : ∀ n, (∀ j < n, f j = g j) → pkF w f n = pkF w g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pkF]
    rw [pkF_congr w n (fun j hj => h (j + 1) (by omega)), h 0 (by omega)]

lemma pkF_zero (w : ℕ) : ∀ n, pkF w (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [pkF]; rw [pkF_zero w n]; simp

lemma pkF_add (w : ℕ) : ∀ (n : ℕ) (f g : ℕ → ℕ), pkF w f n + pkF w g n = pkF w (fun j => f j + g j) n
  | 0, _, _ => by simp [pkF]
  | n + 1, f, g => by
    simp only [pkF]
    rw [← pkF_add w n]
    ring

lemma pkF_mul_left (w c : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), c * pkF w f n = pkF w (fun j => c * f j) n
  | 0, _ => by simp [pkF]
  | n + 1, f => by
    simp only [pkF]
    rw [← pkF_mul_left w c n]
    ring

lemma pkF_eq_zero (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pkF w f n = 0 → ∀ j < n, f j = 0
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, f, h, j, hj => by
    simp only [pkF] at h
    have h1 : 2 ^ w * pkF w (fun j => f (j + 1)) n = 0 := by omega
    have h2 : f 0 = 0 := by omega
    rcases j with _ | j
    · exact h2
    · have : pkF w (fun j => f (j + 1)) n = 0 := by
        rcases Nat.mul_eq_zero.mp h1 with h | h
        · exact absurd h (by positivity)
        · exact h
      exact pkF_eq_zero w n _ this j (by omega)

lemma pkF_zero_iff (w n : ℕ) (f : ℕ → ℕ) : pkF w f n = 0 ↔ ∀ j < n, f j = 0 := by
  constructor
  · exact pkF_eq_zero w n f
  · intro h
    rw [pkF_congr w n h]
    exact pkF_zero w n

lemma pkF_lt (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < 2 ^ w) → pkF w f n < 2 ^ (w * n)
  | 0, _, _ => by simp [pkF]
  | n + 1, f, h => by
    simp only [pkF]
    have h1 := pkF_lt w n (fun j => f (j + 1)) (fun j hj => h (j + 1) (by omega))
    have h0 := h 0 (by omega)
    have : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by rw [← pow_add]; ring_nf
    rw [this]
    calc 2 ^ w * pkF w (fun j => f (j + 1)) n + f 0 < 2 ^ w * pkF w (fun j => f (j + 1)) n + 2 ^ w := by
          omega
      _ = 2 ^ w * (pkF w (fun j => f (j + 1)) n + 1) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_left _ h1

lemma pkF_testBit (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < 2 ^ w) →
    ∀ x < n, ∀ t < w, (pkF w f n).testBit (w * x + t) = (f x).testBit t
  | 0, _, _, x, hx, _, _ => absurd hx (Nat.not_lt_zero _)
  | n + 1, f, hf, x, hx, t, ht => by
    simp only [pkF]
    rw [Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    rcases x with _ | x
    · simp [ht]
    · have h1 : w * (x + 1) + t = w * x + t + w := by rw [Nat.mul_succ]; omega
      rw [h1, ite_eq_right (by omega), show w * x + t + w - w = w * x + t by omega]
      exact pkF_testBit w n (fun j => f (j + 1)) (fun j hj => hf (j + 1) (by omega)) x (by omega) t ht

lemma pkF_testBit' {w : ℕ} (hw : 0 < w) {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ w) (p : ℕ) :
    (pkF w f n).testBit p = (decide (p / w < n) && (f (p / w)).testBit (p % w)) := by
  by_cases hp : p / w < n
  · have := pkF_testBit w n f hf (p / w) hp (p % w) (Nat.mod_lt _ hw)
    rw [Nat.div_add_mod] at this
    rw [this]
    simp [hp]
  · have hle : w * n ≤ p := by
      have h1 : w * n ≤ w * (p / w) := Nat.mul_le_mul_left w (by omega)
      have h2 := Nat.le_add_right (w * (p / w)) (p % w)
      rw [Nat.div_add_mod] at h2
      omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (pkF_lt w n f hf) (Nat.pow_le_pow_right (by norm_num) hle))]
    simp [hp]

lemma pkF_bitwise {w : ℕ} (hw : 0 < w) {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ w)
    (hg : ∀ j < n, g j < 2 ^ w) (op : ℕ → ℕ → ℕ) (bop : Bool → Bool → Bool)
    (hop : ∀ a b i, (op a b).testBit i = bop (a.testBit i) (b.testBit i)) (hff : bop false false = false)
    (hlt : ∀ a b, a < 2 ^ w → b < 2 ^ w → op a b < 2 ^ w) :
    op (pkF w f n) (pkF w g n) = pkF w (fun j => op (f j) (g j)) n := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [hop, pkF_testBit' hw hf, pkF_testBit' hw hg,
    pkF_testBit' hw (f := fun j => op (f j) (g j)) (fun j hj => hlt _ _ (hf j hj) (hg j hj)), hop]
  by_cases hp : p / w < n <;> simp [hp, hff]

lemma pkF_and {w : ℕ} (hw : 0 < w) {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ w)
    (hg : ∀ j < n, g j < 2 ^ w) : pkF w f n &&& pkF w g n = pkF w (fun j => f j &&& g j) n :=
  pkF_bitwise hw hf hg (· &&& ·) (· && ·) (fun a b i => Nat.testBit_and a b i) rfl
    (fun a _ _ hb => Nat.and_lt_two_pow a hb)

lemma pkF_or {w : ℕ} (hw : 0 < w) {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ w)
    (hg : ∀ j < n, g j < 2 ^ w) : pkF w f n ||| pkF w g n = pkF w (fun j => f j ||| g j) n :=
  pkF_bitwise hw hf hg (· ||| ·) (· || ·) (fun a b i => Nat.testBit_or a b i) rfl
    (fun _ _ ha hb => Nat.or_lt_two_pow ha hb)

lemma pkF_xor {w : ℕ} (hw : 0 < w) {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ w)
    (hg : ∀ j < n, g j < 2 ^ w) : pkF w f n ^^^ pkF w g n = pkF w (fun j => f j ^^^ g j) n :=
  pkF_bitwise hw hf hg (· ^^^ ·) (· ^^ ·) (fun a b i => Nat.testBit_xor a b i) rfl
    (fun _ _ ha hb => Nat.xor_lt_two_pow ha hb)

lemma pkF_single (w v : ℕ) : ∀ (n b : ℕ), b < n → pkF w (fun r => if r = b then v else 0) n = v * 2 ^ (w * b)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, b, h => by
    simp only [pkF]
    rcases b with _ | b
    · rw [pkF_congr w n (g := fun _ => 0) (fun j _ => by simp), pkF_zero]
      simp
    · rw [pkF_congr w n (g := fun r => if r = b then v else 0) (fun j _ => by simp),
        pkF_single w v n b (by omega), ite_eq_right (by omega)]
      rw [Nat.mul_succ, pow_add]
      ring

/-! #### the SWAR words, field by field -/

lemma toNat_testBit (c : Bool) (i : ℕ) : c.toNat.testBit i = (decide (i = 0) && c) := by
  cases c
  · simp
  · rcases i with _ | i
    · rfl
    · cases h : Nat.testBit 1 (i + 1)
      · simp [h]
      · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h) (by omega)

lemma beq_zero_iff (x : ℕ) : Nat.beq x 0 = true ↔ x = 0 :=
  ⟨Nat.eq_of_beq_eq_true, by rintro rfl; rfl⟩

lemma spread_eq {n : ℕ} (hn : n ≤ 31) (P : ℕ) :
    Nat.land (Nat.mul (Nat.land P (2 ^ n - 1)) (pkF 31 (fun _ => 1) n)) (pkF 32 (fun _ => 1) n) =
      pkF 32 (fun r => (P.testBit r).toNat) n := by
  have hP : P &&& (2 ^ n - 1) < 2 ^ 31 :=
    lt_of_lt_of_le (Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos))
      (Nat.pow_le_pow_right (by norm_num) hn)
  show (P &&& (2 ^ n - 1)) * pkF 31 (fun _ => 1) n &&& pkF 32 (fun _ => 1) n = _
  rw [pkF_mul_left]
  simp only [mul_one]
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and, pkF_testBit' (by norm_num) (fun _ _ => hP),
    pkF_testBit' (by norm_num) (f := fun _ => 1) (fun _ _ => by norm_num),
    pkF_testBit' (by norm_num) (f := fun r => (P.testBit r).toNat)
      (fun r _ => lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)),
    toNat_testBit]
  by_cases h0 : p % 32 = 0
  · by_cases hx : p / 32 < n
    · have e1 : p / 31 = p / 32 := by omega
      have e2 : p % 31 = p / 32 := by omega
      rw [e1, e2, Nat.testBit_and, Nat.testBit_two_pow_sub_one, h0]
      simp [hx]
    · simp [hx]
  · have : Nat.testBit 1 (p % 32) = false := by
      cases h : Nat.testBit 1 (p % 32)
      · rfl
      · exact absurd (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h) h0
    simp [this, h0]

lemma covr_lt (r : ℕ) : ∀ sl : List (ℕ × ℕ), (∀ s ∈ sl, s.2 < 2 ^ 32) → covr r sl < 2 ^ 32
  | [], _ => by show 0 < 2 ^ 32; norm_num
  | s :: sl, h => by
    show cond (s.1.testBit r) (covr r sl ||| s.2) (covr r sl) < 2 ^ 32
    have h1 := covr_lt r sl (fun s' hs => h s' (List.mem_cons_of_mem _ hs))
    have h2 := h s (List.mem_cons_self ..)
    cases s.1.testBit r
    · exact h1
    · exact Nat.or_lt_two_pow h1 h2

lemma covS_eq {n : ℕ} (hn : n ≤ 31) : ∀ sl : List (ℕ × ℕ), (∀ s ∈ sl, s.2 < 2 ^ 32) →
    covS (2 ^ n - 1) (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) sl = pkF 32 (fun r => covr r sl) n
  | [], _ => (pkF_zero 32 n).symm
  | s :: sl, h => by
    have ht : ∀ s' ∈ sl, s'.2 < 2 ^ 32 := fun s' hs => h s' (List.mem_cons_of_mem _ hs)
    have h2 := h s (List.mem_cons_self ..)
    show Nat.lor (covS (2 ^ n - 1) (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) sl)
      (Nat.mul s.2 (Nat.land (Nat.mul (Nat.land s.1 (2 ^ n - 1)) (pkF 31 (fun _ => 1) n))
        (pkF 32 (fun _ => 1) n))) = _
    rw [spread_eq hn, covS_eq hn sl ht]
    show pkF 32 (fun r => covr r sl) n ||| s.2 * pkF 32 (fun r => (s.1.testBit r).toNat) n = _
    rw [pkF_mul_left, pkF_or (by norm_num) (fun r _ => covr_lt r sl ht)
      (fun r _ => by
        cases s.1.testBit r
        · simp
        · simpa using h2)]
    apply pkF_congr
    intro r _
    show _ = cond (s.1.testBit r) (covr r sl ||| s.2) (covr r sl)
    cases s.1.testBit r <;> simp

lemma goodS_field (x : ℕ) (hx : x < 2 ^ 31) : x &&& (x + (2 ^ 31 - 1)) = x &&& (x - 1) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  · have e : x + (2 ^ 31 - 1) = 2 ^ 31 * 1 + (x - 1) := by omega
    rw [e]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega)]
    by_cases hi : i < 31
    · simp [hi]
    · rw [ite_eq_right hi, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp

lemma mem_dl (Nf : ℕ → ℕ) : ∀ (k m : ℕ) (d : ℕ × ℕ), d ∈ dl Nf m k ↔ m ≤ d.1 ∧ d.1 < m + k ∧ d.2 = Nf d.1
  | 0, m, d => by simp [dl]; omega
  | k + 1, m, d => by
    show d ∈ (m, Nf m) :: dl Nf (m + 1) k ↔ _
    rw [List.mem_cons, mem_dl Nf k (m + 1) d]
    constructor
    · rintro (e | ⟨h1, h2, h3⟩)
      · subst e; simp
      · exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · left; ext <;> simp [← e, h3]
      · right; exact ⟨by omega, by omega, h3⟩

lemma check_iff (sl : List (ℕ × ℕ)) : ∀ done : List (ℕ × ℕ),
    check sl done = true ↔ ∀ d ∈ done, goodB (d.2 ^^^ (d.2 &&& covr d.1 sl)) = true
  | [] => by simp [check]
  | d :: done => by
    show and (goodB (d.2 ^^^ (d.2 &&& covr d.1 sl))) (check sl done) = true ↔ _
    rw [Bool.and_eq_true, check_iff sl done]
    simp

theorem checkS_eq {n : ℕ} (hn : n ≤ 31) {Nf : ℕ → ℕ} (hN : ∀ r < n, Nf r < 2 ^ 31) (m : ℕ)
    (sl : List (ℕ × ℕ)) (hsl : ∀ s ∈ sl, s.2 < 2 ^ 32) :
    checkS (2 ^ n - 1) (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) (pkF 32 (fun _ => 2 ^ 31 - 1) n) sl
      (pkF 32 (Nv Nf m) n) = check sl (dl Nf m (n - m)) := by
  have hNv : ∀ r < n, Nv Nf m r < 2 ^ 31 := by
    intro r hr; unfold Nv; split_ifs
    · exact hN r hr
    · norm_num
  have hNv32 : ∀ r < n, Nv Nf m r < 2 ^ 32 := fun r hr => lt_trans (hNv r hr) (by norm_num)
  have hc : ∀ r < n, covr r sl < 2 ^ 32 := fun r _ => covr_lt r sl hsl
  have hx : ∀ r < n, Nv Nf m r ^^^ (Nv Nf m r &&& covr r sl) < 2 ^ 31 :=
    fun r hr => Nat.xor_lt_two_pow (hNv r hr) (lt_of_le_of_lt Nat.and_le_left (hNv r hr))
  show Nat.beq (Nat.land _ (Nat.add _ _)) 0 = _
  show Nat.beq ((pkF 32 (Nv Nf m) n ^^^ (pkF 32 (Nv Nf m) n &&& covS (2 ^ n - 1) (pkF 31 (fun _ => 1) n)
      (pkF 32 (fun _ => 1) n) sl)) &&& ((pkF 32 (Nv Nf m) n ^^^ (pkF 32 (Nv Nf m) n &&& covS (2 ^ n - 1)
      (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) sl)) + pkF 32 (fun _ => 2 ^ 31 - 1) n)) 0 = _
  rw [covS_eq hn sl hsl, pkF_and (by norm_num) hNv32 hc,
    pkF_xor (by norm_num) hNv32 (fun r hr => Nat.and_lt_two_pow _ (hc r hr)), pkF_add,
    pkF_and (by norm_num) (fun r hr => lt_trans (hx r hr) (by norm_num)) (fun r hr => by have := hx r hr; omega)]
  apply Bool.eq_iff_iff.2
  rw [beq_zero_iff, pkF_zero_iff, check_iff]
  constructor
  · intro h d hd
    rw [mem_dl] at hd
    obtain ⟨h1, h2, h3⟩ := hd
    have hr : d.1 < n := by omega
    have := h d.1 hr
    rw [goodS_field _ (hx d.1 hr)] at this
    unfold Nv at this
    rw [ite_eq_left h1, ← h3] at this
    unfold goodB
    rw [this]
    rfl
  · intro h r hr
    rw [goodS_field _ (hx r hr)]
    unfold Nv
    split_ifs with h1
    · have := h (r, Nf r) ((mem_dl Nf (n - m) m (r, Nf r)).2 ⟨h1, by omega, rfl⟩)
      exact Nat.eq_of_beq_eq_true this
    · simp

/-! #### the search -/

lemma searchS_succ (Ms Sp Mk Gl : ℕ) (Zf Nf : ℕ → ℕ) (b NP : ℕ) (sl : List (ℕ × ℕ)) :
    searchS Ms Sp Mk Gl Zf Nf (b + 1) NP sl =
      pickR (Nat.pow 2 b) (Zf b) sl
        (fun sl' => @Bool.rec (fun _ => Bool) false
          (searchS Ms Sp Mk Gl Zf Nf b (Nat.add (Nat.mul (Nf b) (Nat.pow 2 (Nat.mul 32 b))) NP) sl')
          (checkS Ms Sp Mk Gl sl' (Nat.add (Nat.mul (Nf b) (Nat.pow 2 (Nat.mul 32 b))) NP)))
        0 true := rfl

lemma search_succ (Zf Nf : ℕ → ℕ) (b : ℕ) (done sl : List (ℕ × ℕ)) :
    search Zf Nf (b + 1) done sl =
      pick b (Zf b) sl
        (fun sl' => and (check sl' ((b, Nf b) :: done)) (search Zf Nf b ((b, Nf b) :: done) sl')) 0 true := rfl

lemma NP_step {n : ℕ} (Nf : ℕ → ℕ) {b : ℕ} (hb : b < n) :
    Nat.add (Nat.mul (Nf b) (Nat.pow 2 (Nat.mul 32 b))) (pkF 32 (Nv Nf (b + 1)) n) = pkF 32 (Nv Nf b) n := by
  show Nf b * 2 ^ (32 * b) + pkF 32 (Nv Nf (b + 1)) n = _
  rw [← pkF_single 32 (Nf b) n b hb, pkF_add]
  apply pkF_congr
  intro r _
  unfold Nv
  by_cases e : r = b
  · subst e; simp
  · rw [ite_eq_right e]
    by_cases h : b + 1 ≤ r
    · rw [ite_eq_left h, ite_eq_left (by omega)]; simp
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma pick_congr (b Z : ℕ) : ∀ (sl : List (ℕ × ℕ)) (k1 k2 : List (ℕ × ℕ) → Bool) (pP : ℕ) (pb : Bool),
    (∀ s ∈ sl, s.2 < 2 ^ 32) → (∀ l : List (ℕ × ℕ), (∀ s ∈ l, s.2 < 2 ^ 32) → k1 l = k2 l) →
    pick b Z sl k1 pP pb = pick b Z sl k2 pP pb
  | [], _, _, _, _, _, hk => hk [] (by simp)
  | s :: sl, k1, k2, pP, pb, hs, hk => by
    have hs0 := hs s (List.mem_cons_self ..)
    have hsl : ∀ s' ∈ sl, s'.2 < 2 ^ 32 := fun s' h => hs s' (List.mem_cons_of_mem _ h)
    show or (and (not (and (Nat.beq s.1 pP) (not pb)))
              (pick b Z sl (fun l => k1 ((s.1 + 2 ^ b, s.2 &&& Z) :: l)) s.1 true))
         (pick b Z sl (fun l => k1 (s :: l)) s.1 false) =
      or (and (not (and (Nat.beq s.1 pP) (not pb)))
              (pick b Z sl (fun l => k2 ((s.1 + 2 ^ b, s.2 &&& Z) :: l)) s.1 true))
         (pick b Z sl (fun l => k2 (s :: l)) s.1 false)
    rw [pick_congr b Z sl (fun l => k1 ((s.1 + 2 ^ b, s.2 &&& Z) :: l))
        (fun l => k2 ((s.1 + 2 ^ b, s.2 &&& Z) :: l)) s.1 true hsl
        (fun l hl => hk _ (by
          intro x hx
          rcases List.mem_cons.1 hx with e | e
          · subst e; exact lt_of_le_of_lt Nat.and_le_left hs0
          · exact hl x e)),
      pick_congr b Z sl (fun l => k1 (s :: l)) (fun l => k2 (s :: l)) s.1 false hsl
        (fun l hl => hk _ (by
          intro x hx
          rcases List.mem_cons.1 hx with e | e
          · subst e; exact hs0
          · exact hl x e))]

theorem searchS_eq {n : ℕ} (hn : n ≤ 31) (Zf Nf : ℕ → ℕ) (hN : ∀ r < n, Nf r < 2 ^ 31) :
    ∀ m, m ≤ n → ∀ sl : List (ℕ × ℕ), (∀ s ∈ sl, s.2 < 2 ^ 32) →
      searchS (2 ^ n - 1) (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) (pkF 32 (fun _ => 2 ^ 31 - 1) n)
        Zf Nf m (pkF 32 (Nv Nf m) n) sl = search Zf Nf m (dl Nf m (n - m)) sl
  | 0, _, _, _ => rfl
  | b + 1, hm, sl, hsl => by
    rw [searchS_succ, search_succ, NP_step Nf (by omega : b < n), pickR_eq]
    have hdl : (b, Nf b) :: dl Nf (b + 1) (n - (b + 1)) = dl Nf b (n - b) := by
      rw [show n - b = n - (b + 1) + 1 by omega]
      rfl
    rw [hdl]
    apply pick_congr b (Zf b) sl _ _ 0 true hsl
    intro l hl
    rw [searchS_eq hn Zf Nf hN b (by omega) l hl, checkS_eq hn hN b l hl]
    rfl

/-- a child leaf of `split_node`, checked in the SWAR form -/
theorem childS {n : ℕ} (hn : n ≤ 31) {Zf Nf : ℕ → ℕ} (hN : ∀ r < n, Nf r < 2 ^ 31) {b : ℕ} (hb : b ≤ n)
    {ce : List (ℕ × ℕ)} (hce : ∀ s ∈ ce, s.2 < 2 ^ 32)
    (h : @Bool.rec (fun _ => Bool) false
      (searchS (2 ^ n - 1) (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) (pkF 32 (fun _ => 2 ^ 31 - 1) n)
        Zf Nf b (pkF 32 (Nv Nf b) n) ce)
      (checkS (2 ^ n - 1) (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) (pkF 32 (fun _ => 2 ^ 31 - 1) n)
        ce (pkF 32 (Nv Nf b) n)) = false) :
    and (check ce (dl Nf b (n - b))) (search Zf Nf b (dl Nf b (n - b)) ce) = false := by
  rw [← checkS_eq hn hN b ce hce, ← searchS_eq hn Zf Nf hN b hb ce hce]
  exact h

theorem searchS_false {n : ℕ} (hn : n ≤ 31) {Zf Nf : ℕ → ℕ} (hN : ∀ r < n, Nf r < 2 ^ 31) {m : ℕ} (hm : m ≤ n)
    {sl : List (ℕ × ℕ)} (hsl : ∀ s ∈ sl, s.2 < 2 ^ 32)
    (h : searchS (2 ^ n - 1) (pkF 31 (fun _ => 1) n) (pkF 32 (fun _ => 1) n) (pkF 32 (fun _ => 2 ^ 31 - 1) n)
        Zf Nf m (pkF 32 (Nv Nf m) n) sl = false) :
    search Zf Nf m (dl Nf m (n - m)) sl = false := by
  rw [← searchS_eq hn Zf Nf hN m hm sl hsl]
  exact h

end Fee869

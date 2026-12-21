/-!
# AG25 closure lemma for MANY tables: cheap instance header (namespace AG25V)

Appended after `Closure.lean` (AG25C) and `multi_Closure.lean` (AG25M); the DFS (`AG25M.dfsM`,
`mainM`, `nodeM`, `rootM`) is unchanged.  What changes is how the instance is given and checked:

* the K tables are NOT given as lists; they are DEFINED from the packed rows `P i`
  (`cellT P c w q k i j` = low `c` bits of subfield `j*q + k` (width `w`) of `P i`),
  so the entry weights `e.p = P r` need no table-against-packing check;
* `row_eq`: if `P < 2^(w*q*30)` and `P &&& guardR c w q = 0` (every subfield < 2^c, subfield q-1
  of every column field zero) then `P = pk (w*q) (TT …) 30`; the kernel checks 25 ANDs;
* `good_of`: with `w = c + 11` (so 750 cells of < 2^c never reach 2^(c+10)) the totals in `Good`
  hold by arithmetic, not by evaluation.
So the header costs O(25) big-number operations instead of O(750·K) table lookups.
-/

namespace AG25V
open AG25C AG25M

/-- cell `(i, j)` of table `k`: low `c` bits of subfield `j*q + k` (width `w`) of the packed row `i` -/
def cellT (P : List ℕ) (c w q : ℕ) (k : ℕ) (i : Fin 25) (j : ℕ) : ℕ :=
  (P.getD i.val 0) / 2 ^ (w * (j * q + k)) % 2 ^ c

/-- the bits a packed row must not use -/
def guardR (c w q : ℕ) : ℕ :=
  pk (w * q) (fun _ => pk w (fun k => if k + 1 = q then 2 ^ w - 1 else 2 ^ c * (2 ^ (w - c) - 1)) q) 30

lemma pk_lt (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ j < n, f j < 2 ^ b) → pk b f n < 2 ^ (b * n)
  | 0, _, _ => by simp [pk]
  | n + 1, f, h => by
    simp only [pk]
    have h1 := pk_lt b n (fun j => f (j + 1)) (fun j hj => h (j + 1) (by omega))
    have h0 := h 0 (by omega)
    have : 2 ^ (b * (n + 1)) = 2 ^ b * 2 ^ (b * n) := by rw [← pow_add]; ring_nf
    rw [this]
    calc 2 ^ b * pk b (fun j => f (j + 1)) n + f 0 < 2 ^ b * pk b (fun j => f (j + 1)) n + 2 ^ b := by
          omega
      _ = 2 ^ b * (pk b (fun j => f (j + 1)) n + 1) := by ring
      _ ≤ 2 ^ b * 2 ^ (b * n) := Nat.mul_le_mul_left _ h1

lemma pk_split (w : ℕ) : ∀ (a n : ℕ) (g : ℕ → ℕ),
    pk w g (a + n) = pk w g a + 2 ^ (w * a) * pk w (fun t => g (a + t)) n
  | 0, n, g => by simp [pk]
  | a + 1, n, g => by
    rw [show a + 1 + n = (a + n) + 1 by omega]
    simp only [pk]
    rw [pk_split w a n (fun j => g (j + 1))]
    have hc : (fun t => g (a + t + 1)) = (fun t => g (a + 1 + t)) := by
      funext t; congr 1; omega
    rw [hc, show w * (a + 1) = w + w * a by ring, pow_add]
    ring

lemma pk_digits (w : ℕ) : ∀ (n x : ℕ), x < 2 ^ (w * n) → pk w (fun t => x / 2 ^ (w * t) % 2 ^ w) n = x
  | 0, x, h => by simp at h; simp [pk, h]
  | n + 1, x, h => by
    simp only [pk]
    have hx : x / 2 ^ w < 2 ^ (w * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add]
      rw [show w * n + w = w * (n + 1) by ring]; exact h
    have hc : (fun j => x / 2 ^ (w * (j + 1)) % 2 ^ w) = (fun t => x / 2 ^ w / 2 ^ (w * t) % 2 ^ w) := by
      funext t
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w * (t + 1) = w + w * t by ring]
    rw [hc, pk_digits w n (x / 2 ^ w) hx]
    simp only [mul_zero, pow_zero, Nat.div_one]
    exact Nat.div_add_mod x (2 ^ w)

lemma pk_reshape (w q : ℕ) : ∀ (n : ℕ) (g : ℕ → ℕ),
    pk w g (q * n) = pk (w * q) (fun j => pk w (fun k => g (j * q + k)) q) n
  | 0, g => by simp [pk]
  | n + 1, g => by
    rw [show q * (n + 1) = q + q * n by ring, pk_split, pk_reshape w q n]
    simp only [pk]
    have hc : (fun j => pk w (fun k => g (q + (j * q + k))) q) =
        (fun j => pk w (fun k => g ((j + 1) * q + k)) q) := by
      funext j; congr 1; funext k; congr 1; ring
    rw [hc]
    simp only [zero_mul, zero_add]
    ring

lemma lt_of_and_mask {x c w : ℕ} (hcw : c ≤ w) (hx : x < 2 ^ w)
    (h : x &&& 2 ^ c * (2 ^ (w - c) - 1) = 0) : x < 2 ^ c := by
  have hxe : x = 2 ^ c * (x / 2 ^ c) + x % 2 ^ c := (Nat.div_add_mod x _).symm
  have hm : x % 2 ^ c < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
  have h0 : (0 : ℕ) < 2 ^ c := Nat.two_pow_pos c
  have hd : x / 2 ^ c < 2 ^ (w - c) := by
    rw [Nat.div_lt_iff_lt_mul h0, ← pow_add, Nat.sub_add_cancel hcw]; exact hx
  rw [hxe, show 2 ^ c * (2 ^ (w - c) - 1) = 2 ^ c * (2 ^ (w - c) - 1) + 0 by simp,
    two_pow_mul_add_and hm h0, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd] at h
  rw [Nat.and_zero, add_zero] at h
  have h3 : x / 2 ^ c = 0 := by
    rcases Nat.mul_eq_zero.mp h with h4 | h4
    · exact absurd h4 (Nat.pos_iff_ne_zero.mp h0)
    · exact h4
  have h5 := Nat.div_add_mod x (2 ^ c)
  rw [h3, mul_zero, zero_add] at h5
  omega

/-- a guarded packed row is the packing of its cells -/
theorem row_eq (c w NK P : ℕ) (hcw : c ≤ w) (hlt : P < 2 ^ (w * (NK + 1) * 30))
    (hg : P &&& guardR c w (NK + 1) = 0) :
    P = pk (w * (NK + 1)) (fun j => pk w (fun k => P / 2 ^ (w * (j * (NK + 1) + k)) % 2 ^ c) NK) 30 := by
  set q := NK + 1 with hq
  set g : ℕ → ℕ := fun t => P / 2 ^ (w * t) % 2 ^ w with hgdef
  have hglt : ∀ t, g t < 2 ^ w := fun t => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hP : P = pk (w * q) (fun j => pk w (fun k => g (j * q + k)) q) 30 := by
    rw [← pk_reshape, pk_digits w (q * 30) P (by rw [← mul_assoc]; exact hlt)]
  set hF : ℕ → ℕ := fun k => if k + 1 = q then 2 ^ w - 1 else 2 ^ c * (2 ^ (w - c) - 1) with hFdef
  have hFlt : ∀ k, hF k < 2 ^ w := by
    intro k
    simp only [hFdef]
    split_ifs
    · exact fm_lt w
    · have h1 : 2 ^ c * (2 ^ (w - c) - 1) < 2 ^ c * 2 ^ (w - c) :=
        Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.two_pow_pos c)
      rwa [← pow_add, Nat.add_sub_cancel' hcw] at h1
  have hz : ∀ j < 30, ∀ k < q, g (j * q + k) &&& hF k = 0 := by
    intro j hj k hk
    have hg' := hg
    rw [hP] at hg'
    unfold guardR at hg'
    rw [pk_and (w * q) 30 _ _ (fun j _ => pk_lt w q _ (fun k _ => hglt _))
      (fun j _ => pk_lt w q _ (fun k _ => hFlt k))] at hg'
    have h1 := pk_eq_zero _ 30 _ hg' j hj
    rw [pk_and w q _ _ (fun k _ => hglt _) (fun k _ => hFlt k)] at h1
    exact pk_eq_zero w q _ h1 k hk
  have hlast : ∀ j < 30, g (j * q + NK) = 0 := by
    intro j hj
    have := hz j hj NK (by omega)
    simp only [hFdef, show NK + 1 = q from rfl, ite_true, Nat.and_two_pow_sub_one_eq_mod] at this
    rwa [Nat.mod_eq_of_lt (hglt _)] at this
  have hcell : ∀ j < 30, ∀ k < NK, g (j * q + k) = P / 2 ^ (w * (j * q + k)) % 2 ^ c := by
    intro j hj k hk
    have := hz j hj k (by omega)
    simp only [hFdef, show k + 1 ≠ q by omega, ite_false] at this
    have h2 := lt_of_and_mask hcw (hglt _) this
    rw [← Nat.mod_eq_of_lt h2]
    simp only [hgdef]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hcw)
  conv_lhs => rw [hP]
  apply pk_congr
  intro j hj
  rw [show q = NK + 1 from rfl, pk_split w NK 1]
  simp only [pk, mul_zero, zero_add, add_zero]
  rw [show (fun t => g (j * (NK + 1) + t)) = (fun t => g (j * q + t)) from rfl, hlast j hj]
  simp only [mul_zero, add_zero]
  apply pk_congr
  intro k hk
  exact hcell j hj k hk

/-- the tables of the instance -/
abbrev TV (P : List ℕ) (c NK : ℕ) : ℕ → Fin 25 → ℕ → ℕ := cellT P c (c + 11) (NK + 1)

lemma cellT_lt (P : List ℕ) (c w q k : ℕ) (i : Fin 25) (j : ℕ) : cellT P c w q k i j < 2 ^ c :=
  Nat.mod_lt _ (Nat.two_pow_pos c)

/-- `Good` from the three decided equalities; the total bounds hold by arithmetic -/
theorem good_of (P : List ℕ) (c NK b d KM C H : ℕ) (cap : ℕ → ℕ)
    (hd : d = c + 10) (hb : b = (c + 11) * (NK + 1)) (hKM : KM = 2 ^ b - 1)
    (hC : C = pk (d + 1) (fun k => 2 ^ d - 1 - cap k) NK) (hH : H = pk (d + 1) (fun _ => 2 ^ d) NK) :
    Good b d NK KM C H cap (TV P c NK) := by
  have hcell : ∀ k i j, TV P c NK k i j ≤ 2 ^ c - 1 := by
    intro k i j
    exact Nat.le_sub_one_of_lt (cellT_lt P c (c + 11) (NK + 1) k i j)
  have h750 : ∀ (f : Fin 25 → ℕ → ℕ) (B : ℕ), (∀ i j, f i j ≤ B) →
      ∑ i : Fin 25, ∑ j ∈ Finset.range 30, f i j ≤ 750 * B := by
    intro f B hf
    calc ∑ i : Fin 25, ∑ j ∈ Finset.range 30, f i j ≤ ∑ _i : Fin 25, ∑ _j ∈ Finset.range 30, B :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hf i j))
      _ = 750 * B := by simp; ring
  have hpc : (1 : ℕ) ≤ 2 ^ c := Nat.one_le_two_pow
  refine ⟨hKM, ?_, ?_, hC, hH⟩
  · -- every packed cell is < 2^((d+1)·NK); 750 of them stay below 2^b - 1
    have hTT : ∀ i j, TT d NK (TV P c NK) i j ≤ 2 ^ ((d + 1) * NK) - 1 := by
      intro i j
      have := pk_lt (d + 1) NK (fun k => TV P c NK k i j) (fun k _ => by
        have h1 := cellT_lt P c (c + 11) (NK + 1) k i j
        have h2 : 2 ^ c ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le h1 h2)
      unfold TT; omega
    have h1 := h750 _ _ hTT
    have hX : (1 : ℕ) ≤ 2 ^ ((d + 1) * NK) := Nat.one_le_two_pow
    have hb' : 2 ^ b = 2 ^ ((d + 1) * NK) * 2 ^ (c + 11) := by
      rw [hb, ← pow_add, hd]; ring_nf
    have h11 : (2048 : ℕ) ≤ 2 ^ (c + 11) := by
      calc (2048 : ℕ) = 2 ^ 11 := by norm_num
        _ ≤ 2 ^ (c + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 750 * (2 ^ ((d + 1) * NK) - 1) < 2 ^ b - 1 := by
      rw [hb']
      have := Nat.mul_le_mul_left (2 ^ ((d + 1) * NK)) h11
      omega
    exact lt_of_le_of_lt h1 this
  · intro k _
    have h1 := h750 _ _ (fun i j => hcell k i j)
    have h2 : 2 ^ d = 1024 * 2 ^ c := by rw [hd, pow_add]; ring
    have h3 : 750 * (2 ^ c - 1) < 2 ^ d := by omega
    exact lt_of_le_of_lt h1 h3

/-- the cheap well-formedness test (decided by the kernel) -/
def EntC (m : List ℕ) (b G : ℕ) (P : List ℕ) (A F : Finset (Fin 25)) (e : Ent) : Prop :=
  e.ez = EX b (fun j => okN m e.r.val j) ∧ e.em = EX b (fun j => ¬ okN m e.r.val j) ∧
  e.p = P.getD e.r.val 0 ∧ e.p < 2 ^ (b * 30) ∧ e.p &&& G = 0 ∧
  (e.fl = 0 → e.r ∈ A) ∧ (e.fl = 2 → e.r ∈ F)

instance (m b G P A F e) : Decidable (EntC m b G P A F e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def WFC (m : List ℕ) (b G : ℕ) (P : List ℕ) (A F : Finset (Fin 25)) (rs : List Ent) : Prop :=
  (rs.map Ent.r).Nodup ∧ (∀ e ∈ rs, EntC m b G P A F e) ∧ Rok rs = true

instance (m b G P A F rs) : Decidable (WFC m b G P A F rs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem wf_of (m : List ℕ) (P : List ℕ) (c NK b d G : ℕ) (A F : Finset (Fin 25)) (rs : List Ent)
    (hd : d = c + 10) (hb : b = (c + 11) * (NK + 1)) (hG : G = guardR c (c + 11) (NK + 1))
    (h : WFC m b G P A F rs) : WF m b (TT d NK (TV P c NK)) A F rs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun e he => ?_, h3⟩
  obtain ⟨hez, hem, hp, hlt, hg, hf0, hf2⟩ := h2 e he
  refine ⟨hez, hem, ?_, hf0, hf2⟩
  rw [hb] at hlt ⊢
  rw [hG] at hg
  rw [row_eq c (c + 11) NK e.p (by omega) hlt hg]
  unfold TT
  rw [hd]
  apply pk_congr
  intro j _
  apply pk_congr
  intro k _
  simp only [TV, cellT, hp]

end AG25V


/-!
# covlist: closure DFS with column coefficients `u` and a pattern-indexed cap
For a parameter record `P` (row masks `m`, prices `T`, column prices `bw`, coefficient `t`,
residual column sets `Rk`, the five S columns `s0..s4`, forced-out rows `F`, other class
columns `Sp`, pattern rows `rj`, packed pattern table `Vt`), `dfs` proves
`∀ closed V, F out, no column of Sp in cols V: Wt P V < Vf Vt vb (patR V rj)`.
-/

namespace AG25L
open AG25C

structure Prm where
  m : List ℕ
  b : ℕ
  K : ℕ
  T : Fin 25 → ℕ → ℕ
  bw : ℕ → ℕ
  t : ℕ
  RkM : List ℕ
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  s4 : ℕ
  F : Finset (Fin 25)
  Sp : Finset ℕ
  rj : List (Fin 25)
  Vt : ℕ
  vb : ℕ
  Bt : ℕ
  B6 : ℕ
  spx : ℕ

/-- residual rows of column `k` -/
def Rk (P : Prm) (k : ℕ) : Finset (Fin 25) :=
  Finset.univ.filter fun i => (P.RkM.getD k 0).testBit i.val = true

lemma mem_Rk {P : Prm} {k : ℕ} {i : Fin 25} : i ∈ Rk P k ↔ (P.RkM.getD k 0).testBit i.val = true := by
  simp [Rk]

def sN (P : Prm) : ℕ → ℕ
  | 0 => P.s0
  | 1 => P.s1
  | 2 => P.s2
  | 3 => P.s3
  | _ => P.s4

/-- the middle case of `u`: some S column covers the residual rows outside `V` -/
def Z3c (P : Prm) (k : ℕ) (V : Finset (Fin 25)) : Prop :=
  (∀ i ∈ Rk P k, i ∈ V ∨ okN P.m i.val P.s0) ∨ (∀ i ∈ Rk P k, i ∈ V ∨ okN P.m i.val P.s1) ∨
  (∀ i ∈ Rk P k, i ∈ V ∨ okN P.m i.val P.s2) ∨ (∀ i ∈ Rk P k, i ∈ V ∨ okN P.m i.val P.s3) ∨
  (∀ i ∈ Rk P k, i ∈ V ∨ okN P.m i.val P.s4)

instance (P : Prm) (k : ℕ) (V : Finset (Fin 25)) : Decidable (Z3c P k V) := by
  unfold Z3c; infer_instance

def uM (P : Prm) (k : ℕ) (V : Finset (Fin 25)) : ℕ :=
  if Rk P k ⊆ V then 6 else if Z3c P k V then P.t else 2

/-- the list weight of a row set -/
def Wt (P : Prm) (V : Finset (Fin 25)) : ℕ :=
  ∑ k ∈ colsF P.m V, ((∑ i ∈ V, P.T i k.val) + uM P k.val V * P.bw k.val)

def closedU (P : Prm) (V : Finset (Fin 25)) : Prop :=
  ∀ i : Fin 25, (∀ j ∈ colsF P.m V, (P.m.getD i.val 0).testBit j.val = false) → i ∈ V

/-- state predicates over the excluded rows `O` -/
def zP (P : Prm) (O : Finset (Fin 25)) (k : ℕ) : Prop := ∀ i ∈ O, i ∉ Rk P k
def yP (P : Prm) (n : ℕ) (O : Finset (Fin 25)) (k : ℕ) : Prop :=
  ∀ i ∈ O, i ∈ Rk P k → okN P.m i.val (sN P n)

instance (P O) : DecidablePred (zP P O) := fun k => by unfold zP; infer_instance
instance (P n O) : DecidablePred (yP P n O) := fun k => by unfold yP; infer_instance

structure Ent where
  r : Fin 25
  fl : ℕ
  ez : ℕ
  em : ℕ
  p : ℕ
  R : ℕ
  nz : ℕ
  y0 : ℕ
  y1 : ℕ
  y2 : ℕ
  y3 : ℕ
  y4 : ℕ
  pa : ℕ
  lv : ℕ

def EntOK (P : Prm) (e : Ent) : Prop :=
  e.ez = EX P.b (fun k => okN P.m e.r.val k) ∧ e.em = EX P.b (fun k => ¬ okN P.m e.r.val k) ∧
  e.p = pk P.b (P.T e.r) 30 ∧
  e.nz = EX P.b (fun k => (P.RkM.getD k 0).testBit e.r.val = false) ∧
  e.y0 = EX P.b (fun k => (P.RkM.getD k 0).testBit e.r.val = true → okN P.m e.r.val P.s0) ∧
  e.y1 = EX P.b (fun k => (P.RkM.getD k 0).testBit e.r.val = true → okN P.m e.r.val P.s1) ∧
  e.y2 = EX P.b (fun k => (P.RkM.getD k 0).testBit e.r.val = true → okN P.m e.r.val P.s2) ∧
  e.y3 = EX P.b (fun k => (P.RkM.getD k 0).testBit e.r.val = true → okN P.m e.r.val P.s3) ∧
  e.y4 = EX P.b (fun k => (P.RkM.getD k 0).testBit e.r.val = true → okN P.m e.r.val P.s4) ∧
  e.pa = patR (Finset.univ \ {e.r}) P.rj ∧ (e.fl = 2 → e.r ∈ P.F)

instance (P e) : Decidable (EntOK P e) := by unfold EntOK; infer_instance

def rowsL (rs : List Ent) : Finset (Fin 25) := (rs.map Ent.r).toFinset

def RofL : List Ent → ℕ
  | [] => 0
  | e :: _ => e.R

def RokL : List Ent → Bool
  | [] => true
  | e :: rs => Nat.beq e.R (e.p + RofL rs) && RokL rs

def lvOf (P : Prm) : List Ent → ℕ
  | [] => P.spx
  | e :: _ => e.lv

def LVok (P : Prm) : List Ent → Bool
  | [] => true
  | e :: rs => Nat.beq e.lv (e.ez &&& lvOf P rs) && LVok P rs

def WF (P : Prm) (rs : List Ent) : Prop :=
  (rs.map Ent.r).Nodup ∧ (∀ e ∈ rs, EntOK P e) ∧ RokL rs = true ∧ LVok P rs = true

instance (P rs) : Decidable (WF P rs) := by unfold WF; infer_instance

/-- instance-level facts, decided once -/
def Good (P : Prm) : Prop :=
  P.K = 2 ^ P.b - 1 ∧
  (∑ i : Fin 25, ∑ k ∈ Finset.range 30, P.T i k) + ∑ k ∈ Finset.range 30, 6 * P.bw k < 2 ^ P.b - 1 ∧
  2 ≤ P.t ∧ P.t ≤ 6 ∧ P.Bt = pk P.b (fun k => (P.t - 2) * P.bw k) 30 ∧
  P.B6 = pk P.b (fun k => (6 - P.t) * P.bw k) 30 ∧ P.spx = EX P.b (fun k => k ∈ P.Sp) ∧
  P.rj.length = 12 ∧ monoChk (Vf P.Vt P.vb) = true

instance (P) : Decidable (Good P) := by unfold Good; infer_instance

structure St where
  E : ℕ
  Sw : ℕ
  Z6 : ℕ
  Y0 : ℕ
  Y1 : ℕ
  Y2 : ℕ
  Y3 : ℕ
  Y4 : ℕ
  Pm : ℕ
  X : List ℕ

def inc (e : Ent) (s : St) : St :=
  ⟨s.E &&& e.ez, s.Sw + e.p, s.Z6, s.Y0, s.Y1, s.Y2, s.Y3, s.Y4, s.Pm, s.X⟩

def exc (e : Ent) (s : St) : St :=
  ⟨s.E, s.Sw, s.Z6 &&& e.nz, s.Y0 &&& e.y0, s.Y1 &&& e.y1, s.Y2 &&& e.y2, s.Y3 &&& e.y3,
    s.Y4 &&& e.y4, s.Pm &&& e.pa, cond (Nat.beq e.fl 2) s.X (e.em :: s.X)⟩

def bval (P : Prm) (s : St) (R : ℕ) : ℕ :=
  (((s.Sw + R) &&& s.E) + (P.Bt &&& ((s.Y0 ||| s.Y1 ||| s.Y2 ||| s.Y3 ||| s.Y4) &&& s.E)) +
    (P.B6 &&& (s.Z6 &&& s.E))) % P.K

def bnd (P : Prm) (s : St) (R : ℕ) : Bool := Nat.blt (bval P s R) (Vf P.Vt P.vb s.Pm)

def dfs (P : Prm) : List Ent → St → Bool :=
  @List.rec Ent (fun _ => St → Bool)
    (fun s => cond (bnd P s 0) true (cond (Nat.beq (s.E &&& P.spx) 0) false true))
    (fun e _ ih s =>
      cond (bnd P s e.R) true
        (cond (Nat.beq (s.E &&& e.lv) 0)
          (and
            (cond (Nat.beq e.fl 2) true
              (cond (anyZ (s.E &&& e.ez) s.X) true (ih (inc e s))))
            (cond (Nat.beq e.fl 2) (ih (exc e s))
              (cond (Nat.beq (s.E &&& e.em) 0) true (ih (exc e s)))))
          true))

def Inv (P : Prm) (rs : List Ent) (I O : Finset (Fin 25)) (s : St) : Prop :=
  s.E = EX P.b (colP P.m I) ∧
  s.Sw = pk P.b (fun k => 2 * P.bw k + ∑ i ∈ I, P.T i k) 30 ∧
  s.Z6 = EX P.b (zP P O) ∧
  s.Y0 = EX P.b (yP P 0 O) ∧ s.Y1 = EX P.b (yP P 1 O) ∧ s.Y2 = EX P.b (yP P 2 O) ∧
  s.Y3 = EX P.b (yP P 3 O) ∧ s.Y4 = EX P.b (yP P 4 O) ∧
  s.Pm = patR (Finset.univ \ O) P.rj ∧
  Disjoint I O ∧ (∀ i ∈ I, i ∉ rowsL rs) ∧ (∀ i ∈ O, i ∉ rowsL rs) ∧
  ∀ em ∈ s.X, ∃ x ∈ O, em = EX P.b (fun j => ¬ okN P.m x.val j)

def Sound (P : Prm) (rs : List Ent) (s : St) : Prop :=
  WF P rs → ∀ I O, Inv P rs I O s → ∀ V : Finset (Fin 25), closedU P V →
    (∀ i ∈ P.F, i ∉ V) → (∀ k ∈ P.Sp, ¬ colP P.m V k) →
    I ⊆ V → Disjoint V O → V ⊆ I ∪ rowsL rs →
    Wt P V < Vf P.Vt P.vb (patR V P.rj)

/-! ### packing: or, and with an expanded mask -/

lemma two_pow_mul_add_or {b x y a c : ℕ} (ha : a < 2 ^ b) (hc : c < 2 ^ b) :
    (2 ^ b * x + a) ||| (2 ^ b * y + c) = 2 ^ b * (x ||| y) + (a ||| c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hac : a ||| c < 2 ^ b := Nat.or_lt_two_pow ha hc
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split_ifs <;> simp [Nat.testBit_or]

lemma pk_or (b : ℕ) : ∀ (n : ℕ) (f g : ℕ → ℕ), (∀ j < n, f j < 2 ^ b) → (∀ j < n, g j < 2 ^ b) →
    pk b f n ||| pk b g n = pk b (fun j => f j ||| g j) n
  | 0, _, _, _, _ => by simp [pk]
  | n + 1, f, g, hf, hg => by
    simp only [pk]
    rw [two_pow_mul_add_or (hf 0 (by omega)) (hg 0 (by omega)),
      pk_or b n _ _ (fun j hj => hf (j + 1) (by omega)) (fun j hj => hg (j + 1) (by omega))]

lemma EX_or (b : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    EX b P ||| EX b Q = EX b (fun j => P j ∨ Q j) := by
  unfold EX
  rw [pk_or]
  · apply pk_congr
    intro j _
    by_cases hp : P j <;> by_cases hq : Q j <;> simp [hp, hq]
  · intro j _; split_ifs
    · exact fm_lt b
    · exact Nat.two_pow_pos b
  · intro j _; split_ifs
    · exact fm_lt b
    · exact Nat.two_pow_pos b

lemma pk_and_EX (b : ℕ) (f : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hf : ∀ j < 30, f j < 2 ^ b) :
    pk b f 30 &&& EX b Q = pk b (fun j => if Q j then f j else 0) 30 := by
  unfold EX
  rw [pk_and]
  · apply pk_congr
    intro j hj
    by_cases hq : Q j
    · simp only [hq, ite_true, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (hf j hj)
    · simp [hq]
  · exact hf
  · intro j _; split_ifs
    · exact fm_lt b
    · exact Nat.two_pow_pos b

lemma EX_and_ne_zero (b : ℕ) (hb : 0 < 2 ^ b - 1) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] (h : Nat.beq (EX b P &&& EX b Q) 0 = false) : ∃ j < 30, P j ∧ Q j := by
  by_contra hne
  push_neg at hne
  have h0 : EX b P &&& EX b Q = 0 := by
    rw [EX_and]
    have : pk b (fun j => if P j ∧ Q j then 2 ^ b - 1 else 0) 30 = pk b (fun _ => 0) 30 := by
      apply pk_congr
      intro j hj
      have : ¬ (P j ∧ Q j) := fun h => hne j hj h.1 h.2
      simp [this]
    unfold EX; rw [this, pk_zero]
  rw [h0] at h
  exact absurd h (by decide)

/-! ### list facts -/

lemma rowsL_cons (e : Ent) (rs : List Ent) : rowsL (e :: rs) = insert e.r (rowsL rs) := by
  simp [rowsL]

lemma WF_tail {P : Prm} {e : Ent} {rs : List Ent} (h : WF P (e :: rs)) :
    WF P rs ∧ EntOK P e ∧ e.r ∉ rowsL rs ∧ e.R = e.p + RofL rs ∧ e.lv = e.ez &&& lvOf P rs := by
  obtain ⟨hnd, hent, hR, hL⟩ := h
  simp only [List.map_cons, List.nodup_cons] at hnd
  simp only [RokL, Bool.and_eq_true] at hR
  simp only [LVok, Bool.and_eq_true] at hL
  refine ⟨⟨hnd.2, fun x hx => hent x (List.mem_cons_of_mem _ hx), hR.2, hL.2⟩,
    hent e (List.mem_cons_self ..), ?_, Nat.eq_of_beq_eq_true hR.1, Nat.eq_of_beq_eq_true hL.1⟩
  simpa [rowsL] using hnd.1

lemma RofL_eq {P : Prm} : ∀ rs : List Ent, WF P rs →
    RofL rs = pk P.b (fun j => ∑ i ∈ rowsL rs, P.T i j) 30
  | [], _ => by simp [RofL, rowsL, pk_zero]
  | e :: rs, h => by
    obtain ⟨h1, h2, h3, h4, -⟩ := WF_tail h
    rw [show RofL (e :: rs) = e.R from rfl, h4, RofL_eq rs h1, h2.2.2.1, pk_add, rowsL_cons]
    apply pk_congr
    intro j _
    rw [Finset.sum_insert h3]

lemma lvOf_eq {P : Prm} (hspx : P.spx = EX P.b (fun k => k ∈ P.Sp)) : ∀ rs : List Ent, WF P rs →
    lvOf P rs = EX P.b (fun k => k ∈ P.Sp ∧ ∀ i ∈ rowsL rs, okN P.m i.val k)
  | [], _ => by
    rw [show lvOf P [] = P.spx from rfl, hspx]
    apply EX_congr; intro k; simp [rowsL]
  | e :: rs, h => by
    obtain ⟨h1, h2, -, -, h5⟩ := WF_tail h
    rw [show lvOf P (e :: rs) = e.lv from rfl, h5, lvOf_eq hspx rs h1, h2.1, EX_and]
    apply EX_congr; intro k
    rw [rowsL_cons]
    simp only [Finset.forall_mem_insert]
    tauto

/-! ### the bound -/

lemma Wt_range (P : Prm) (V : Finset (Fin 25)) :
    Wt P V = ∑ k ∈ Finset.range 30,
      if colP P.m V k then (∑ i ∈ V, P.T i k) + uM P k V * P.bw k else 0 := by
  unfold Wt colsF
  rw [Finset.sum_filter]
  exact Fin.sum_univ_eq_sum_range
    (fun k => if colP P.m V k then (∑ i ∈ V, P.T i k) + uM P k V * P.bw k else 0) 30

/-- per-column bound used by `bval` -/
def fB (P : Prm) (I Rw O : Finset (Fin 25)) (k : ℕ) : ℕ :=
  ((if colP P.m I k then 2 * P.bw k + ∑ i ∈ I, P.T i k + ∑ i ∈ Rw, P.T i k else 0) +
    if ((((yP P 0 O k ∨ yP P 1 O k) ∨ yP P 2 O k) ∨ yP P 3 O k) ∨ yP P 4 O k) ∧ colP P.m I k
      then (P.t - 2) * P.bw k else 0) +
    if zP P O k ∧ colP P.m I k then (6 - P.t) * P.bw k else 0

lemma u_le (P : Prm) (ht : 2 ≤ P.t ∧ P.t ≤ 6) (k : ℕ) (V O : Finset (Fin 25))
    (hVO : Disjoint V O) :
    uM P k V * P.bw k ≤ 2 * P.bw k +
      (if (((yP P 0 O k ∨ yP P 1 O k) ∨ yP P 2 O k) ∨ yP P 3 O k) ∨ yP P 4 O k
        then (P.t - 2) * P.bw k else 0) +
      (if zP P O k then (6 - P.t) * P.bw k else 0) := by
  have hO : ∀ i ∈ O, i ∉ V := fun i hi hv => Finset.disjoint_left.1 hVO hv hi
  have key : ∀ n, (∀ i ∈ Rk P k, i ∈ V ∨ okN P.m i.val (sN P n)) → yP P n O k := by
    intro n h i hi hr
    rcases h i hr with h | h
    · exact absurd h (hO i hi)
    · exact h
  unfold uM
  by_cases h6 : Rk P k ⊆ V
  · have hz : zP P O k := fun i hi hr => hO i hi (h6 hr)
    have hy : yP P 0 O k := key 0 (fun i hr => Or.inl (h6 hr))
    rw [if_pos h6, if_pos (Or.inl (Or.inl (Or.inl (Or.inl hy)))), if_pos hz]
    have h6e : 6 * P.bw k = 2 * P.bw k + (P.t - 2) * P.bw k + (6 - P.t) * P.bw k := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    exact le_of_eq h6e
  · rw [if_neg h6]
    by_cases h3 : Z3c P k V
    · rw [if_pos h3]
      have hy : (((yP P 0 O k ∨ yP P 1 O k) ∨ yP P 2 O k) ∨ yP P 3 O k) ∨ yP P 4 O k := by
        rcases h3 with h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (key 0 h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (key 1 h))))
        · exact Or.inl (Or.inl (Or.inr (key 2 h)))
        · exact Or.inl (Or.inr (key 3 h))
        · exact Or.inr (key 4 h)
      rw [if_pos hy]
      have : P.t = 2 + (P.t - 2) := by omega
      calc P.t * P.bw k = 2 * P.bw k + (P.t - 2) * P.bw k := by
            conv_lhs => rw [this]
            rw [Nat.add_mul]
        _ ≤ _ := Nat.le_add_right _ _
    · rw [if_neg h3]
      omega

lemma Wt_le_fB (P : Prm) (ht : 2 ≤ P.t ∧ P.t ≤ 6) (I Rw O V : Finset (Fin 25))
    (hd : Disjoint I Rw) (hIV : I ⊆ V) (hV : V ⊆ I ∪ Rw) (hVO : Disjoint V O) :
    Wt P V ≤ ∑ k ∈ Finset.range 30, fB P I Rw O k := by
  rw [Wt_range]
  apply Finset.sum_le_sum
  intro k _
  by_cases hc : colP P.m V k
  · have hcI : colP P.m I k := fun i hi => hc i (hIV hi)
    rw [if_pos hc]
    have h1 : ∑ i ∈ V, P.T i k ≤ ∑ i ∈ I, P.T i k + ∑ i ∈ Rw, P.T i k := by
      rw [← Finset.sum_union hd]
      exact Finset.sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => Nat.zero_le _)
    have h2 := u_le P ht k V O hVO
    unfold fB
    generalize uM P k V * P.bw k = U at *
    split_ifs at h2 ⊢ <;> first | omega | (exfalso; tauto)
  · rw [if_neg hc]; exact Nat.zero_le _

lemma fB_le (P : Prm) (ht : 2 ≤ P.t ∧ P.t ≤ 6) (I Rw O : Finset (Fin 25)) (hd : Disjoint I Rw)
    (k : ℕ) : fB P I Rw O k ≤ 6 * P.bw k + ∑ i : Fin 25, P.T i k := by
  have h1 : ∑ i ∈ I, P.T i k + ∑ i ∈ Rw, P.T i k ≤ ∑ i : Fin 25, P.T i k := by
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
  have h2 : 2 * P.bw k + (P.t - 2) * P.bw k + (6 - P.t) * P.bw k = 6 * P.bw k := by
    rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  unfold fB
  generalize (P.t - 2) * P.bw k = A at *
  generalize (6 - P.t) * P.bw k = B at *
  generalize ∑ i ∈ I, P.T i k = SI at *
  generalize ∑ i ∈ Rw, P.T i k = SR at *
  generalize ∑ i : Fin 25, P.T i k = SU at *
  split_ifs <;> first | omega | (exfalso; tauto)

lemma bval_eq {P : Prm} (hG : Good P) {rs : List Ent} (hwf : WF P rs) {I O : Finset (Fin 25)}
    {s : St} (hinv : Inv P rs I O s) :
    bval P s (RofL rs) = ∑ k ∈ Finset.range 30, fB P I (rowsL rs) O k := by
  obtain ⟨hK, htot, ht2, ht6, hBt, hB6, -, -, -⟩ := hG
  obtain ⟨hE, hS, hZ, hY0, hY1, hY2, hY3, hY4, -, -, hdis, -, -⟩ := hinv
  have hd : Disjoint I (rowsL rs) := Finset.disjoint_left.2 hdis
  have ht : 2 ≤ P.t ∧ P.t ≤ 6 := ⟨ht2, ht6⟩
  have hsum : ∑ k ∈ Finset.range 30, fB P I (rowsL rs) O k < 2 ^ P.b - 1 := by
    calc ∑ k ∈ Finset.range 30, fB P I (rowsL rs) O k
        ≤ ∑ k ∈ Finset.range 30, (6 * P.bw k + ∑ i : Fin 25, P.T i k) :=
          Finset.sum_le_sum (fun k _ => fB_le P ht I _ O hd k)
      _ = (∑ i : Fin 25, ∑ k ∈ Finset.range 30, P.T i k) + ∑ k ∈ Finset.range 30, 6 * P.bw k := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, add_comm]
      _ < _ := htot
  -- each column value of the three summands is below 2^b
  have hcol : ∀ k ∈ Finset.range 30, 6 * P.bw k + ∑ i : Fin 25, P.T i k < 2 ^ P.b := by
    intro k hk
    have : 6 * P.bw k + ∑ i : Fin 25, P.T i k ≤
        (∑ i : Fin 25, ∑ k ∈ Finset.range 30, P.T i k) + ∑ k ∈ Finset.range 30, 6 * P.bw k := by
      have a1 : ∑ i : Fin 25, P.T i k ≤ ∑ i : Fin 25, ∑ k ∈ Finset.range 30, P.T i k :=
        Finset.sum_le_sum (fun i _ =>
          Finset.single_le_sum (f := fun k => P.T i k) (fun _ _ => Nat.zero_le _) hk)
      have a2 : 6 * P.bw k ≤ ∑ k ∈ Finset.range 30, 6 * P.bw k :=
        Finset.single_le_sum (f := fun k => 6 * P.bw k) (fun _ _ => Nat.zero_le _) hk
      generalize ∑ i : Fin 25, ∑ k ∈ Finset.range 30, P.T i k = X1 at *
      generalize ∑ k ∈ Finset.range 30, 6 * P.bw k = X2 at *
      generalize ∑ i : Fin 25, P.T i k = X3 at *
      omega
    omega
  have hIR : ∀ k, ∑ i ∈ I, P.T i k + ∑ i ∈ rowsL rs, P.T i k ≤ ∑ i : Fin 25, P.T i k := by
    intro k
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hf1 : ∀ j < 30, 2 * P.bw j + ∑ i ∈ I, P.T i j + ∑ i ∈ rowsL rs, P.T i j < 2 ^ P.b := by
    intro j hj; have := hcol j (Finset.mem_range.2 hj); have := hIR j; omega
  have hf2 : ∀ j < 30, (P.t - 2) * P.bw j < 2 ^ P.b := by
    intro j hj; have := hcol j (Finset.mem_range.2 hj)
    have : (P.t - 2) * P.bw j ≤ 6 * P.bw j := Nat.mul_le_mul_right _ (by omega)
    omega
  have hf3 : ∀ j < 30, (6 - P.t) * P.bw j < 2 ^ P.b := by
    intro j hj; have := hcol j (Finset.mem_range.2 hj)
    have : (6 - P.t) * P.bw j ≤ 6 * P.bw j := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold bval
  rw [hK, hE, hS, hZ, hY0, hY1, hY2, hY3, hY4, hBt, hB6, RofL_eq rs hwf, pk_add,
    EX_or, EX_or, EX_or, EX_or, EX_and, EX_and]
  rw [pk_and_EX _ _ _ (by intro j hj; simpa [add_assoc] using hf1 j hj),
    pk_and_EX _ _ _ hf2, pk_and_EX _ _ _ hf3, pk_add, pk_add, pk_mod]
  · rfl
  · exact hsum

lemma Pm_lt {P : Prm} (hG : Good P) (O : Finset (Fin 25)) :
    patR O P.rj < 2 ^ 12 := by
  have := patR_lt O P.rj
  rwa [hG.2.2.2.2.2.2.2.1] at this

/-- the bound test is sound -/
lemma bound_case {P : Prm} (hG : Good P) {rs : List Ent} (hwf : WF P rs) {I O : Finset (Fin 25)}
    {s : St} (hinv : Inv P rs I O s) (hb : bnd P s (RofL rs) = true) (V : Finset (Fin 25))
    (hIV : I ⊆ V) (hVO : Disjoint V O) (hV : V ⊆ I ∪ rowsL rs) :
    Wt P V < Vf P.Vt P.vb (patR V P.rj) := by
  have hd : Disjoint I (rowsL rs) := Finset.disjoint_left.2 hinv.2.2.2.2.2.2.2.2.2.2.1
  have h1 := Wt_le_fB P ⟨hG.2.2.1, hG.2.2.2.1⟩ I (rowsL rs) O V hd hIV hV hVO
  rw [← bval_eq hG hwf hinv] at h1
  have h2 : bval P s (RofL rs) + 1 ≤ Vf P.Vt P.vb s.Pm := Nat.le_of_ble_eq_true hb
  have hPm : s.Pm = patR (Finset.univ \ O) P.rj := hinv.2.2.2.2.2.2.2.2.1
  have h3 : Vf P.Vt P.vb s.Pm ≤ Vf P.Vt P.vb (patR V P.rj) := by
    rw [hPm]
    apply mono_le hG.2.2.2.2.2.2.2.2 (Pm_lt hG _)
    apply patR_mono
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact Finset.disjoint_left.1 hVO hv
  omega

/-- live class columns: some column of Sp stays in `cols V` -/
lemma live_case {P : Prm} (hG : Good P) {rs : List Ent} (hwf : WF P rs) {I O : Finset (Fin 25)}
    {s : St} (hinv : Inv P rs I O s) (hl : Nat.beq (s.E &&& lvOf P rs) 0 = false)
    (V : Finset (Fin 25)) (hSp : ∀ k ∈ P.Sp, ¬ colP P.m V k) (hV : V ⊆ I ∪ rowsL rs) : False := by
  have hpos : 0 < 2 ^ P.b - 1 := lt_of_le_of_lt (Nat.zero_le _) hG.2.1
  rw [hinv.1, lvOf_eq hG.2.2.2.2.2.2.1 rs hwf] at hl
  obtain ⟨k, -, hcI, hkS, hall⟩ := EX_and_ne_zero P.b hpos _ _ hl
  apply hSp k hkS
  intro i hi
  rcases Finset.mem_union.1 (hV hi) with h | h
  · exact hcI i h
  · exact hall i h

lemma EX_ins_z (P : Prm) (O : Finset (Fin 25)) (r : Fin 25) :
    EX P.b (zP P O) &&& EX P.b (fun k => (P.RkM.getD k 0).testBit r.val = false) =
      EX P.b (zP P (insert r O)) := by
  rw [EX_and]; apply EX_congr; intro k
  simp only [zP, Finset.forall_mem_insert, mem_Rk, Bool.not_eq_true]
  tauto

lemma EX_ins_y (P : Prm) (n : ℕ) (O : Finset (Fin 25)) (r : Fin 25) :
    EX P.b (yP P n O) &&&
      EX P.b (fun k => (P.RkM.getD k 0).testBit r.val = true → okN P.m r.val (sN P n)) =
      EX P.b (yP P n (insert r O)) := by
  rw [EX_and]; apply EX_congr; intro k
  simp only [yP, Finset.forall_mem_insert, mem_Rk]
  tauto

/-! ### one node -/

lemma node_sound {P : Prm} (hG : Good P) (e : Ent) (rs : List Ent) (s : St)
    (hin : e.fl = 2 ∨ anyZ (s.E &&& e.ez) s.X = true ∨ Sound P rs (inc e s))
    (hex : (e.fl ≠ 2 ∧ s.E &&& e.em = 0) ∨ Sound P rs (exc e s)) :
    Sound P (e :: rs) s := by
  intro hwf I O hinv V hcl hF hSp hIV hVO hV
  obtain ⟨hwf', ⟨hez, hem, hp, hnz, hy0, hy1, hy2, hy3, hy4, hpa, hfl2⟩, hnr, -, -⟩ := WF_tail hwf
  obtain ⟨hE, hS, hZ, hY0, hY1, hY2, hY3, hY4, hPm, hIO, hIr, hOr, hX⟩ := hinv
  have hpos : 0 < 2 ^ P.b - 1 := lt_of_le_of_lt (Nat.zero_le _) hG.2.1
  have hrI : e.r ∉ I := fun h => hIr _ h (by rw [rowsL_cons]; exact Finset.mem_insert_self _ _)
  have hrO : e.r ∉ O := fun h => hOr _ h (by rw [rowsL_cons]; exact Finset.mem_insert_self _ _)
  have hcolV : ∀ j ∈ colsF P.m V, colP P.m I j.val := by
    intro j hj i hi
    exact (Finset.mem_filter.1 hj).2 i (hIV hi)
  by_cases hrV : e.r ∈ V
  · -- include branch
    have hI'V : insert e.r I ⊆ V := Finset.insert_subset hrV hIV
    rcases hin with h2 | hz | hs
    · exact absurd hrV (hF _ (hfl2 h2))
    · exfalso
      obtain ⟨em, hemX, hz0⟩ := anyZ_spec _ _ hz
      obtain ⟨x, hxO, rfl⟩ := hX em hemX
      rw [hE, hez, EX_and] at hz0
      have hx := EX_and_eq_zero P.b hpos _ _ hz0
      have hxV : x ∉ V := fun h => Finset.disjoint_left.1 hVO h hxO
      apply hxV
      apply hcl x
      intro j hj
      by_contra hne
      exact hx j.val j.isLt ⟨hcolV j hj, (Finset.mem_filter.1 hj).2 e.r hrV⟩ hne
    · apply hs hwf' (insert e.r I) O ?_ V hcl hF hSp hI'V hVO
      · intro v hv
        rcases Finset.mem_union.1 (hV hv) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
        · rw [rowsL_cons] at h
          rcases Finset.mem_insert.1 h with h | h
          · exact Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ h
      · refine ⟨?_, ?_, hZ, hY0, hY1, hY2, hY3, hY4, hPm, ?_, ?_, ?_, hX⟩
        · show s.E &&& e.ez = _
          rw [hE, hez, EX_and]
          apply EX_congr
          intro j
          simp only [colP, Finset.forall_mem_insert]
          tauto
        · show s.Sw + e.p = _
          rw [hS, hp, pk_add]
          apply pk_congr
          intro j _
          rw [Finset.sum_insert hrI]
          ring
        · rw [Finset.disjoint_insert_left]; exact ⟨hrO, hIO⟩
        · intro i hi
          rcases Finset.mem_insert.1 hi with h | h
          · exact h ▸ hnr
          · intro h'
            exact hIr i h (by rw [rowsL_cons]; exact Finset.mem_insert_of_mem h')
        · intro i hi h'
          exact hOr i hi (by rw [rowsL_cons]; exact Finset.mem_insert_of_mem h')
  · -- exclude branch
    rcases hex with ⟨h0, hz⟩ | hs
    · exfalso
      apply hrV
      apply hcl e.r
      intro j hj
      rw [hE, hem] at hz
      have hx := EX_and_eq_zero P.b hpos _ _ hz
      by_contra hne
      exact hx j.val j.isLt (hcolV j hj) hne
    · have hV' : V ⊆ I ∪ rowsL rs := by
        intro v hv
        rcases Finset.mem_union.1 (hV hv) with h | h
        · exact Finset.mem_union_left _ h
        · rw [rowsL_cons] at h
          rcases Finset.mem_insert.1 h with h | h
          · exact absurd (h ▸ hv) hrV
          · exact Finset.mem_union_right _ h
      have hVO' : Disjoint V (insert e.r O) := by
        rw [Finset.disjoint_insert_right]; exact ⟨hrV, hVO⟩
      apply hs hwf' I (insert e.r O) ?_ V hcl hF hSp hIV hVO' hV'
      refine ⟨hE, hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s.Z6 &&& e.nz = _
        rw [hZ, hnz, EX_ins_z]
      · show s.Y0 &&& e.y0 = _
        rw [hY0, hy0]; exact EX_ins_y P 0 O e.r
      · show s.Y1 &&& e.y1 = _
        rw [hY1, hy1]; exact EX_ins_y P 1 O e.r
      · show s.Y2 &&& e.y2 = _
        rw [hY2, hy2]; exact EX_ins_y P 2 O e.r
      · show s.Y3 &&& e.y3 = _
        rw [hY3, hy3]; exact EX_ins_y P 3 O e.r
      · show s.Y4 &&& e.y4 = _
        rw [hY4, hy4]; exact EX_ins_y P 4 O e.r
      · show s.Pm &&& e.pa = _
        rw [hPm, hpa, ← patR_inter]
        congr 1
        ext v
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      · rw [Finset.disjoint_insert_right]; exact ⟨hrI, hIO⟩
      · intro i hi h'
        exact hIr i hi (by rw [rowsL_cons]; exact Finset.mem_insert_of_mem h')
      · intro i hi h'
        rcases Finset.mem_insert.1 hi with h | h
        · exact hnr (h ▸ h')
        · exact hOr i h (by rw [rowsL_cons]; exact Finset.mem_insert_of_mem h')
      · intro em hem'
        change em ∈ cond (Nat.beq e.fl 2) s.X (e.em :: s.X) at hem'
        cases hfb : Nat.beq e.fl 2
        · rw [hfb] at hem'
          rcases List.mem_cons.1 hem' with h | h
          · exact ⟨e.r, Finset.mem_insert_self _ _, h ▸ hem⟩
          · obtain ⟨x, hx, hxe⟩ := hX em h
            exact ⟨x, Finset.mem_insert_of_mem hx, hxe⟩
        · rw [hfb] at hem'
          obtain ⟨x, hx, hxe⟩ := hX em hem'
          exact ⟨x, Finset.mem_insert_of_mem hx, hxe⟩

lemma prune_bnd {P : Prm} (hG : Good P) (e : Ent) (rs : List Ent) (s : St)
    (hb : bnd P s e.R = true) : Sound P (e :: rs) s := by
  intro hwf I O hinv V _ _ _ hIV hVO hV
  exact bound_case hG hwf hinv hb V hIV hVO hV

lemma prune_live {P : Prm} (hG : Good P) (e : Ent) (rs : List Ent) (s : St)
    (hl : Nat.beq (s.E &&& e.lv) 0 = false) : Sound P (e :: rs) s := by
  intro hwf I O hinv V _ _ hSp _ _ hV
  exact (live_case hG hwf hinv hl V hSp hV).elim

/-- `dfs = true` is sound -/
theorem main {P : Prm} (hG : Good P) :
    ∀ (rs : List Ent) (s : St), dfs P rs s = true → Sound P rs s
  | [], s, h => by
    intro hwf I O hinv V _ _ hSp hIV hVO hV
    change cond (bnd P s 0) true (cond (Nat.beq (s.E &&& P.spx) 0) false true) = true at h
    cases hb : bnd P s 0
    · rw [hb] at h
      cases hl : Nat.beq (s.E &&& P.spx) 0
      · exact (live_case hG hwf hinv hl V hSp hV).elim
      · rw [hl] at h; simp at h
    · exact bound_case hG hwf hinv hb V hIV hVO hV
  | e :: rs, s, h => by
    change cond (bnd P s e.R) true
        (cond (Nat.beq (s.E &&& e.lv) 0)
          (and
            (cond (Nat.beq e.fl 2) true
              (cond (anyZ (s.E &&& e.ez) s.X) true (dfs P rs (inc e s))))
            (cond (Nat.beq e.fl 2) (dfs P rs (exc e s))
              (cond (Nat.beq (s.E &&& e.em) 0) true (dfs P rs (exc e s)))))
          true) = true at h
    cases hb : bnd P s e.R
    · rw [hb] at h
      cases hl : Nat.beq (s.E &&& e.lv) 0
      · exact prune_live hG e rs s hl
      · rw [hl] at h
        simp only [Bool.cond_false, Bool.cond_true, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        apply node_sound hG
        · cases hf : Nat.beq e.fl 2
          · rw [hf] at h1
            cases ha : anyZ (s.E &&& e.ez) s.X
            · rw [ha] at h1
              exact Or.inr (Or.inr (main hG rs _ h1))
            · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Nat.eq_of_beq_eq_true hf)
        · cases hf : Nat.beq e.fl 2
          · rw [hf] at h2
            cases hz : Nat.beq (s.E &&& e.em) 0
            · rw [hz] at h2
              exact Or.inr (main hG rs _ h2)
            · exact Or.inl ⟨Nat.ne_of_beq_eq_false hf, Nat.eq_of_beq_eq_true hz⟩
          · rw [hf] at h2
            exact Or.inr (main hG rs _ h2)
    · exact prune_bnd hG e rs s hb

/-- initial state facts (decided) -/
def Init (P : Prm) (s : St) : Prop :=
  s.E = EX P.b (fun _ => True) ∧ s.Sw = pk P.b (fun k => 2 * P.bw k) 30 ∧
  s.Z6 = EX P.b (fun _ => True) ∧ s.Y0 = EX P.b (fun _ => True) ∧ s.Y1 = EX P.b (fun _ => True) ∧
  s.Y2 = EX P.b (fun _ => True) ∧ s.Y3 = EX P.b (fun _ => True) ∧ s.Y4 = EX P.b (fun _ => True) ∧
  s.Pm = patR Finset.univ P.rj ∧ s.X = []

instance (P s) : Decidable (Init P s) := by unfold Init; infer_instance

/-- root: from `Sound` at the full list to the class statement -/
theorem root {P : Prm} (D : List Ent) (s : St) (hI : Init P s)
    (hcov : ∀ i : Fin 25, i ∈ D.map Ent.r) (hwf : WF P D) (hs : Sound P D s) :
    ∀ V : Finset (Fin 25), closedU P V → (∀ i ∈ P.F, i ∉ V) → (∀ k ∈ P.Sp, ¬ colP P.m V k) →
      Wt P V < Vf P.Vt P.vb (patR V P.rj) := by
  intro V hcl hF hSp
  obtain ⟨hE, hS, hZ, hY0, hY1, hY2, hY3, hY4, hPm, hX⟩ := hI
  refine hs hwf ∅ ∅ ?_ V hcl hF hSp (Finset.empty_subset _) (Finset.disjoint_empty_right _) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp, by simp, by simp [hX]⟩
    · rw [hE]; apply EX_congr; intro j
      exact ⟨fun _ i hi => absurd hi (by simp), fun _ => trivial⟩
    · rw [hS]; apply pk_congr; intro j _; simp
    · rw [hZ]; apply EX_congr; intro j; simp [zP]
    · rw [hY0]; apply EX_congr; intro j; simp [yP]
    · rw [hY1]; apply EX_congr; intro j; simp [yP]
    · rw [hY2]; apply EX_congr; intro j; simp [yP]
    · rw [hY3]; apply EX_congr; intro j; simp [yP]
    · rw [hY4]; apply EX_congr; intro j; simp [yP]
    · rw [hPm]; simp
  · intro v _
    have : v ∈ rowsL D := by simpa [rowsL] using hcov v
    simpa using this

end AG25L

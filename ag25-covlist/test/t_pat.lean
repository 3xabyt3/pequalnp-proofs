import Mathlib

/-!
# AG25 closure lemma: verified pruned DFS (generic part)

Rows `Fin 25`, columns `0..29`, `okN m i j` = bit `j` of `m[i]` is 0.  A price table
`T : Fin 25 → ℕ → ℕ`, packed row by row in base `2^b` (`pk`).  `dfs` decides rows in the order
of the entry list `D`; `main` shows `dfs … = true → Sound …`, and `Sound` at the root gives
`∀ closed V, ∑ i ∈ V, ∑ j ∈ cols V, T i j ≤ cap`.
-/

namespace AG25C

/-- `okN m i j`: cell (i, j) is allowed (bit j of row mask i is 0). -/
abbrev okN (m : List ℕ) (i j : ℕ) : Prop := (m.getD i 0).testBit j = false

/-- base `2^b` packing of `f 0, …, f (n-1)` (`f 0` in the low field). -/
def pk (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ b * pk b (fun j => f (j + 1)) n + f 0

/-- expanded mask of a column predicate: field j is `2^b - 1` if `P j`, else 0. -/
def EX (b : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  pk b (fun j => if P j then 2 ^ b - 1 else 0) 30

/-- little-endian base-2^32 chunks (keeps every numeral short) -/
def nat32 (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun c _ ih => c + (ih <<< 32)) l

/-- one entry per row, in DFS order. `fl`: 0 = closure row, 2 = forced out, other = free row. -/
structure Ent where
  r : Fin 25
  fl : ℕ
  ez : ℕ
  em : ℕ
  p : ℕ
  R : ℕ

/-- some `m ∈ X` with `c &&& m = 0` -/
def anyZ (c : ℕ) : List ℕ → Bool :=
  @List.rec ℕ (fun _ => Bool) false (fun m _ ih => cond (Nat.beq (c &&& m) 0) true ih)

/-- the DFS: `E` expanded column mask of the included rows, `S` packed weights of the included
rows, `X` expanded masks of the excluded closure rows. -/
def dfs (K cap : ℕ) : List Ent → ℕ → ℕ → List ℕ → Bool :=
  @List.rec Ent (fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun E S _ => Nat.ble ((S &&& E) % K) cap)
    (fun e _ ih E S X =>
      cond (Nat.ble (((S + e.R) &&& E) % K) cap) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true (ih (E &&& e.ez) (S + e.p) X)))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (ih E S (e.em :: X)))
            (ih E S X))))

def Rof : List Ent → ℕ
  | [] => 0
  | e :: _ => e.R

def Rok : List Ent → Bool
  | [] => true
  | e :: rs => Nat.beq e.R (e.p + Rof rs) && Rok rs

def rowsF (rs : List Ent) : Finset (Fin 25) := (rs.map Ent.r).toFinset

/-- columns allowed for every row of `I` -/
abbrev colP (m : List ℕ) (I : Finset (Fin 25)) (j : ℕ) : Prop := ∀ i ∈ I, okN m i.val j

/-- the column set of `V` exactly as the hub statements write it -/
abbrev colsF (m : List ℕ) (V : Finset (Fin 25)) : Finset (Fin 30) :=
  Finset.univ.filter fun j : Fin 30 => ∀ i ∈ V, (m.getD i.val 0).testBit j.val = false

def closedA (m : List ℕ) (A V : Finset (Fin 25)) : Prop :=
  ∀ i ∈ A, (∀ j ∈ colsF m V, (m.getD i.val 0).testBit j.val = false) → i ∈ V

def load (m : List ℕ) (T : Fin 25 → ℕ → ℕ) (V : Finset (Fin 25)) : ℕ :=
  ∑ i ∈ V, ∑ j ∈ colsF m V, T i j.val

def EntOK (m : List ℕ) (b : ℕ) (T : Fin 25 → ℕ → ℕ) (A F : Finset (Fin 25)) (e : Ent) : Prop :=
  e.ez = EX b (fun j => okN m e.r.val j) ∧ e.em = EX b (fun j => ¬ okN m e.r.val j) ∧
  e.p = pk b (T e.r) 30 ∧ (e.fl = 0 → e.r ∈ A) ∧ (e.fl = 2 → e.r ∈ F)

instance (m b T A F e) : Decidable (EntOK m b T A F e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def WF (m : List ℕ) (b : ℕ) (T : Fin 25 → ℕ → ℕ) (A F : Finset (Fin 25)) (rs : List Ent) : Prop :=
  (rs.map Ent.r).Nodup ∧ (∀ e ∈ rs, EntOK m b T A F e) ∧ Rok rs = true

instance (m b T A F rs) : Decidable (WF m b T A F rs) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Inv (m : List ℕ) (b : ℕ) (T : Fin 25 → ℕ → ℕ) (A : Finset (Fin 25)) (rs : List Ent)
    (I : Finset (Fin 25)) (E S : ℕ) (X : List ℕ) : Prop :=
  E = EX b (colP m I) ∧ S = pk b (fun j => ∑ i ∈ I, T i j) 30 ∧ (∀ i ∈ I, i ∉ rowsF rs) ∧
  ∀ em ∈ X, ∃ x ∈ A, x ∉ I ∧ x ∉ rowsF rs ∧ em = EX b (fun j => ¬ okN m x.val j)

def Sound (m : List ℕ) (b K cap : ℕ) (T : Fin 25 → ℕ → ℕ) (A F : Finset (Fin 25))
    (rs : List Ent) (E S : ℕ) (X : List ℕ) : Prop :=
  WF m b T A F rs → ∀ I, Inv m b T A rs I E S X →
    ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) → I ⊆ V → V ⊆ I ∪ rowsF rs →
      load m T V ≤ cap

/-! ### packing lemmas -/

lemma two_pow_mul_add_and {b x y a c : ℕ} (ha : a < 2 ^ b) (hc : c < 2 ^ b) :
    (2 ^ b * x + a) &&& (2 ^ b * y + c) = 2 ^ b * (x &&& y) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hac : a &&& c < 2 ^ b := Nat.and_lt_two_pow a hc
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split_ifs <;> simp [Nat.testBit_and]

lemma pk_congr (b : ℕ) {f g : ℕ → ℕ} : ∀ n, (∀ j < n, f j = g j) → pk b f n = pk b g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pk]
    rw [pk_congr b n (fun j hj => h (j + 1) (by omega)), h 0 (by omega)]

lemma pk_and (b : ℕ) : ∀ (n : ℕ) (f g : ℕ → ℕ), (∀ j < n, f j < 2 ^ b) → (∀ j < n, g j < 2 ^ b) →
    pk b f n &&& pk b g n = pk b (fun j => f j &&& g j) n
  | 0, _, _, _, _ => by simp [pk]
  | n + 1, f, g, hf, hg => by
    simp only [pk]
    rw [two_pow_mul_add_and (hf 0 (by omega)) (hg 0 (by omega)),
      pk_and b n _ _ (fun j hj => hf (j + 1) (by omega)) (fun j hj => hg (j + 1) (by omega))]

lemma pk_add (b : ℕ) : ∀ (n : ℕ) (f g : ℕ → ℕ), pk b f n + pk b g n = pk b (fun j => f j + g j) n
  | 0, _, _ => by simp [pk]
  | n + 1, f, g => by
    simp only [pk]
    rw [← pk_add b n]
    ring

lemma pk_zero (b : ℕ) : ∀ n, pk b (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [pk]; rw [pk_zero b n]; simp

lemma pk_eq_zero (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pk b f n = 0 → ∀ j < n, f j = 0
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, f, h, j, hj => by
    simp only [pk] at h
    have h1 : 2 ^ b * pk b (fun j => f (j + 1)) n = 0 := by omega
    have h2 : f 0 = 0 := by omega
    rcases j with _ | j
    · exact h2
    · have : pk b (fun j => f (j + 1)) n = 0 := by
        rcases Nat.mul_eq_zero.mp h1 with h | h
        · exact absurd h (by positivity)
        · exact h
      exact pk_eq_zero b n _ this j (by omega)

lemma pk_modEq (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ),
    pk b f n ≡ ∑ j ∈ Finset.range n, f j [MOD 2 ^ b - 1]
  | 0, _ => by simp [pk]; rfl
  | n + 1, f => by
    simp only [pk]
    rw [Finset.sum_range_succ']
    have h2 : 2 ^ b ≡ 1 [MOD 2 ^ b - 1] := by
      have : 2 ^ b = (2 ^ b - 1) + 1 := by have := Nat.one_le_two_pow (n := b); omega
      unfold Nat.ModEq
      conv_lhs => rw [this]
      simp
    have := ((h2.mul (pk_modEq b n (fun j => f (j + 1)))).add_right (f 0))
    simpa using this

lemma pk_mod (b n : ℕ) (f : ℕ → ℕ) (h : ∑ j ∈ Finset.range n, f j < 2 ^ b - 1) :
    pk b f n % (2 ^ b - 1) = ∑ j ∈ Finset.range n, f j := by
  rw [pk_modEq b n f]
  exact Nat.mod_eq_of_lt h

lemma EX_congr (b : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ j, P j ↔ Q j) : EX b P = EX b Q := by
  unfold EX
  apply pk_congr
  intro j _
  by_cases hp : P j
  · simp [hp, (h j).1 hp]
  · have : ¬ Q j := fun q => hp ((h j).2 q)
    simp [hp, this]

lemma fm_lt (b : ℕ) : 2 ^ b - 1 < 2 ^ b := Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos

lemma EX_and (b : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    EX b P &&& EX b Q = EX b (fun j => P j ∧ Q j) := by
  unfold EX
  rw [pk_and]
  · apply pk_congr
    intro j _
    by_cases hp : P j <;> by_cases hq : Q j <;> simp [hp, hq]
  · intro j _; split_ifs
    · exact fm_lt b
    · exact Nat.two_pow_pos b
  · intro j _; split_ifs
    · exact fm_lt b
    · exact Nat.two_pow_pos b

lemma EX_and_eq_zero (b : ℕ) (hb : 0 < 2 ^ b - 1) (P Q : ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] (h : EX b P &&& EX b Q = 0) : ∀ j < 30, P j → ¬ Q j := by
  rw [EX_and] at h
  intro j hj hp hq
  have := pk_eq_zero b 30 _ h j hj
  simp [hp, hq] at this
  omega

/-- masked packed sum, read off modulo `2^b - 1` -/
lemma bound_eval (b : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (htot : ∑ j ∈ Finset.range 30, f j < 2 ^ b - 1) :
    (pk b f 30 &&& EX b P) % (2 ^ b - 1) = ∑ j ∈ Finset.range 30, if P j then f j else 0 := by
  have hf : ∀ j < 30, f j < 2 ^ b := by
    intro j hj
    have : f j ≤ ∑ j ∈ Finset.range 30, f j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    omega
  unfold EX
  rw [pk_and]
  · have : pk b (fun j => f j &&& if P j then 2 ^ b - 1 else 0) 30 =
        pk b (fun j => if P j then f j else 0) 30 := by
      apply pk_congr
      intro j hj
      by_cases hp : P j
      · simp only [hp, ite_true, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (hf j hj)
      · simp [hp]
    rw [this, pk_mod]
    calc ∑ j ∈ Finset.range 30, (if P j then f j else 0) ≤ ∑ j ∈ Finset.range 30, f j := by
          apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
      _ < _ := htot
  · exact hf
  · intro j _; split_ifs
    · exact fm_lt b
    · exact Nat.two_pow_pos b

/-! ### list facts -/

lemma anyZ_spec (c : ℕ) : ∀ X : List ℕ, anyZ c X = true → ∃ em ∈ X, c &&& em = 0
  | [], h => by simp [anyZ] at h
  | m :: X, h => by
    change cond (Nat.beq (c &&& m) 0) true (anyZ c X) = true at h
    cases hb : Nat.beq (c &&& m) 0
    · rw [hb] at h
      obtain ⟨em, hem, h2⟩ := anyZ_spec c X h
      exact ⟨em, List.mem_cons_of_mem _ hem, h2⟩
    · exact ⟨m, List.mem_cons_self .., Nat.eq_of_beq_eq_true hb⟩

lemma rowsF_cons (e : Ent) (rs : List Ent) : rowsF (e :: rs) = insert e.r (rowsF rs) := by
  simp [rowsF]

lemma WF_tail {m b T A F} {e : Ent} {rs : List Ent} (h : WF m b T A F (e :: rs)) :
    WF m b T A F rs ∧ EntOK m b T A F e ∧ e.r ∉ rowsF rs ∧ e.R = e.p + Rof rs := by
  obtain ⟨hnd, hent, hR⟩ := h
  simp only [List.map_cons, List.nodup_cons] at hnd
  simp only [Rok, Bool.and_eq_true] at hR
  refine ⟨⟨hnd.2, fun x hx => hent x (List.mem_cons_of_mem _ hx), hR.2⟩,
    hent e (List.mem_cons_self ..), ?_, Nat.eq_of_beq_eq_true hR.1⟩
  simpa [rowsF] using hnd.1

lemma Rof_eq {m b T A F} : ∀ rs : List Ent, WF m b T A F rs →
    Rof rs = pk b (fun j => ∑ i ∈ rowsF rs, T i j) 30
  | [], _ => by simp [Rof, rowsF, pk_zero]
  | e :: rs, h => by
    obtain ⟨h1, h2, h3, h4⟩ := WF_tail h
    rw [show Rof (e :: rs) = e.R from rfl, h4, Rof_eq rs h1, h2.2.2.1, pk_add, rowsF_cons]
    apply pk_congr
    intro j _
    rw [Finset.sum_insert h3]

/-! ### the bound -/

lemma load_le (m : List ℕ) (T : Fin 25 → ℕ → ℕ) (I Rw V : Finset (Fin 25)) (hd : Disjoint I Rw)
    (hIV : I ⊆ V) (hV : V ⊆ I ∪ Rw) :
    load m T V ≤ ∑ j ∈ Finset.range 30,
      if colP m I j then (∑ i ∈ I, T i j + ∑ i ∈ Rw, T i j) else 0 := by
  unfold load
  calc ∑ i ∈ V, ∑ j ∈ colsF m V, T i j.val
      ≤ ∑ i ∈ V, ∑ j ∈ Finset.range 30, (if colP m I j then T i j else 0) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_filter]
        rw [← Fin.sum_univ_eq_sum_range (fun j => if colP m I j then T i j else 0) 30]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : ∀ i ∈ V, (m.getD i.val 0).testBit j.val = false
        · have : colP m I j.val := fun i hi => hj i (hIV hi)
          rw [if_pos hj, if_pos this]
        · rw [if_neg hj]; exact Nat.zero_le _
    _ ≤ ∑ i ∈ I ∪ Rw, ∑ j ∈ Finset.range 30, (if colP m I j then T i j else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
        rw [Finset.sum_union hd, Finset.sum_comm, Finset.sum_comm (s := Rw), ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp

lemma tot_le (T : Fin 25 → ℕ → ℕ) (I Rw : Finset (Fin 25)) (hd : Disjoint I Rw) :
    ∑ j ∈ Finset.range 30, (∑ i ∈ I, T i j + ∑ i ∈ Rw, T i j) ≤
      ∑ i : Fin 25, ∑ j ∈ Finset.range 30, T i j := by
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_union hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- the bound test is sound -/
lemma bound_case {m b K cap T A F} {rs : List Ent} {E S : ℕ} {X : List ℕ}
    (hK : K = 2 ^ b - 1) (htot : ∑ i : Fin 25, ∑ j ∈ Finset.range 30, T i j < 2 ^ b - 1)
    (hwf : WF m b T A F rs) {I} (hinv : Inv m b T A rs I E S X)
    (hb : Nat.ble (((S + Rof rs) &&& E) % K) cap = true) :
    ∀ V : Finset (Fin 25), I ⊆ V → V ⊆ I ∪ rowsF rs → load m T V ≤ cap := by
  intro V hIV hV
  obtain ⟨hE, hS, hdis, -⟩ := hinv
  have hd : Disjoint I (rowsF rs) := Finset.disjoint_left.2 hdis
  have hle := Nat.le_of_ble_eq_true hb
  rw [hK, hE, hS, Rof_eq rs hwf, pk_add,
    bound_eval b _ _ (lt_of_le_of_lt (tot_le T I _ hd) htot)] at hle
  exact le_trans (load_le m T I _ V hd hIV hV) hle

/-! ### one node -/

lemma node_sound {m b K cap T A F} (hK : K = 2 ^ b - 1)
    (htot : ∑ i : Fin 25, ∑ j ∈ Finset.range 30, T i j < 2 ^ b - 1)
    (e : Ent) (rs : List Ent) (E S : ℕ) (X : List ℕ)
    (hin : e.fl = 2 ∨ anyZ (E &&& e.ez) X = true ∨ Sound m b K cap T A F rs (E &&& e.ez) (S + e.p) X)
    (hex : (e.fl = 0 ∧ E &&& e.em = 0) ∨
      Sound m b K cap T A F rs E S (cond (Nat.beq e.fl 0) (e.em :: X) X)) :
    Sound m b K cap T A F (e :: rs) E S X := by
  intro hwf I hinv V hcl hF hIV hV
  obtain ⟨hwf', ⟨hez, hem, hp, hfl0, hfl2⟩, hnr, -⟩ := WF_tail hwf
  obtain ⟨hE, hS, hdis, hX⟩ := hinv
  have hpos : 0 < 2 ^ b - 1 := lt_of_le_of_lt (Nat.zero_le _) htot
  have hrI : e.r ∉ I := fun h => hdis _ h (by rw [rowsF_cons]; exact Finset.mem_insert_self _ _)
  -- columns of V are columns of I
  have hcolV : ∀ j ∈ colsF m V, colP m I j.val := by
    intro j hj i hi
    exact (Finset.mem_filter.1 hj).2 i (hIV hi)
  by_cases hrV : e.r ∈ V
  · -- include branch
    have hI'V : insert e.r I ⊆ V := Finset.insert_subset hrV hIV
    rcases hin with h2 | hz | hs
    · exact absurd hrV (hF _ (hfl2 h2))
    · exfalso
      obtain ⟨em, hemX, hz0⟩ := anyZ_spec _ X hz
      obtain ⟨x, hxA, hxI, hxr, rfl⟩ := hX em hemX
      rw [hE, hez, EX_and] at hz0
      have hx := EX_and_eq_zero b hpos _ _ hz0
      have hxV : x ∉ V := by
        intro hxV
        rcases Finset.mem_union.1 (hV hxV) with h | h
        · exact hxI h
        · exact hxr h
      apply hxV
      apply hcl x hxA
      intro j hj
      have hj30 : j.val < 30 := j.isLt
      by_contra hne
      apply hx j.val hj30 ⟨hcolV j hj, ?_⟩ hne
      exact (Finset.mem_filter.1 hj).2 e.r hrV
    · apply hs hwf' (insert e.r I) ?_ V hcl hF hI'V
      · intro v hv
        rcases Finset.mem_union.1 (hV hv) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
        · rw [rowsF_cons] at h
          rcases Finset.mem_insert.1 h with h | h
          · exact Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ h
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hE, hez, EX_and]
          apply EX_congr
          intro j
          simp only [colP, Finset.forall_mem_insert]
          tauto
        · rw [hS, hp, pk_add]
          apply pk_congr
          intro j _
          rw [Finset.sum_insert hrI, add_comm]
        · intro i hi
          rcases Finset.mem_insert.1 hi with h | h
          · exact h ▸ hnr
          · intro h'
            exact hdis i h (by rw [rowsF_cons]; exact Finset.mem_insert_of_mem h')
        · intro em hem'
          obtain ⟨x, hxA, hxI, hxr, hxe⟩ := hX em hem'
          refine ⟨x, hxA, ?_, ?_, hxe⟩
          · intro h
            rcases Finset.mem_insert.1 h with h | h
            · exact hxr (by rw [rowsF_cons, h]; exact Finset.mem_insert_self _ _)
            · exact hxI h
          · intro h
            exact hxr (by rw [rowsF_cons]; exact Finset.mem_insert_of_mem h)
  · -- exclude branch
    have hV' : V ⊆ I ∪ rowsF rs := by
      intro v hv
      rcases Finset.mem_union.1 (hV hv) with h | h
      · exact Finset.mem_union_left _ h
      · rw [rowsF_cons] at h
        rcases Finset.mem_insert.1 h with h | h
        · exact absurd (h ▸ hv) hrV
        · exact Finset.mem_union_right _ h
    have hXold : ∀ em ∈ X, ∃ x ∈ A, x ∉ I ∧ x ∉ rowsF rs ∧
        em = EX b (fun j => ¬ okN m x.val j) := by
      intro em hem'
      obtain ⟨x, hxA, hxI, hxr, hxe⟩ := hX em hem'
      exact ⟨x, hxA, hxI, fun h => hxr (by rw [rowsF_cons]; exact Finset.mem_insert_of_mem h), hxe⟩
    have hdis' : ∀ i ∈ I, i ∉ rowsF rs := fun i hi h =>
      hdis i hi (by rw [rowsF_cons]; exact Finset.mem_insert_of_mem h)
    rcases hex with ⟨h0, hz⟩ | hs
    · exfalso
      apply hrV
      apply hcl e.r (hfl0 h0)
      intro j hj
      rw [hE, hem] at hz
      have hx := EX_and_eq_zero b hpos _ _ hz
      by_contra hne
      exact hx j.val j.isLt (hcolV j hj) hne
    · apply hs hwf' I ?_ V hcl hF hIV hV'
      refine ⟨hE, hS, hdis', ?_⟩
      cases hfb : Nat.beq e.fl 0
      · simpa [hfb] using hXold
      · simp only [hfb, Bool.cond_true]
        intro em hem'
        rcases List.mem_cons.1 hem' with h | h
        · exact ⟨e.r, hfl0 (Nat.eq_of_beq_eq_true hfb), hrI, hnr, h ▸ hem⟩
        · exact hXold em h

/-- `dfs = true` is sound -/
theorem main {m b K cap T A F} (hK : K = 2 ^ b - 1)
    (htot : ∑ i : Fin 25, ∑ j ∈ Finset.range 30, T i j < 2 ^ b - 1) :
    ∀ (rs : List Ent) (E S : ℕ) (X : List ℕ), dfs K cap rs E S X = true →
      Sound m b K cap T A F rs E S X
  | [], E, S, X, h => by
    intro hwf I hinv V _ _ hIV hV
    apply bound_case hK htot hwf hinv _ V hIV hV
    have h' : Nat.ble ((S &&& E) % K) cap = true := h
    simpa [Rof] using h'
  | e :: rs, E, S, X, h => by
    change cond (Nat.ble (((S + e.R) &&& E) % K) cap) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true (dfs K cap rs (E &&& e.ez) (S + e.p) X)))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (dfs K cap rs E S (e.em :: X)))
            (dfs K cap rs E S X))) = true at h
    cases hb : Nat.ble (((S + e.R) &&& E) % K) cap
    · rw [hb] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      apply node_sound hK htot
      · cases hf : Nat.beq e.fl 2
        · rw [hf] at h1
          cases ha : anyZ (E &&& e.ez) X
          · rw [ha] at h1
            exact Or.inr (Or.inr (main hK htot rs _ _ _ h1))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Nat.eq_of_beq_eq_true hf)
      · cases hf : Nat.beq e.fl 0
        · rw [hf] at h2
          exact Or.inr (main hK htot rs _ _ _ h2)
        · rw [hf] at h2
          cases hz : Nat.beq (E &&& e.em) 0
          · rw [hz] at h2
            exact Or.inr (main hK htot rs _ _ _ h2)
          · exact Or.inl ⟨Nat.eq_of_beq_eq_true hf, Nat.eq_of_beq_eq_true hz⟩
    · intro hwf I hinv V _ _ hIV hV
      apply bound_case hK htot hwf hinv _ V hIV hV
      simpa [Rof] using hb

/-- root: from `Sound` at the full list to the closed-set statement -/
theorem root {m b K cap T A F} (D : List Ent) (E0 : ℕ)
    (hE0 : E0 = EX b (fun _ => True)) (hcov : ∀ i : Fin 25, i ∈ D.map Ent.r)
    (hwf : WF m b T A F D) (hs : Sound m b K cap T A F D E0 0 []) :
    ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) → load m T V ≤ cap := by
  intro V hcl hF
  apply hs hwf ∅ ?_ V hcl hF (Finset.empty_subset _)
  · intro v _
    have : v ∈ rowsF D := by simpa [rowsF] using hcov v
    simpa using this
  · refine ⟨?_, ?_, by simp, by simp⟩
    · rw [hE0]; apply EX_congr
      intro j
      exact ⟨fun _ i hi => absurd hi (by simp), fun _ => trivial⟩
    · simp [pk_zero]

/-- a pointwise-dominated weight `w ≤ T`, summed over any set of cells of `V` -/
lemma sum_le_load (m : List ℕ) (T : Fin 25 → ℕ → ℕ) (w : Fin 25 × Fin 30 → ℕ)
    (hw : ∀ e, w e ≤ T e.1 e.2.val) (V : Finset (Fin 25)) (s : Finset (Fin 25 × Fin 30))
    (hs : s ⊆ V ×ˢ colsF m V) : ∑ e ∈ s, w e ≤ load m T V := by
  calc ∑ e ∈ s, w e ≤ ∑ e ∈ V ×ˢ colsF m V, w e :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ e ∈ V ×ˢ colsF m V, T e.1 e.2.val := Finset.sum_le_sum (fun e _ => hw e)
    _ = load m T V := by rw [Finset.sum_product]; rfl

/-- real-valued version -/
lemma sum_le_load_real (m : List ℕ) (T : Fin 25 → ℕ → ℕ) (w : Fin 25 × Fin 30 → ℝ)
    (h0 : ∀ e, 0 ≤ w e) (hw : ∀ e, w e ≤ (T e.1 e.2.val : ℝ)) (V : Finset (Fin 25))
    (s : Finset (Fin 25 × Fin 30)) (hs : s ⊆ V ×ˢ colsF m V) :
    ∑ e ∈ s, w e ≤ (load m T V : ℝ) := by
  calc ∑ e ∈ s, w e ≤ ∑ e ∈ V ×ˢ colsF m V, w e :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => h0 e)
    _ ≤ ∑ e ∈ V ×ˢ colsF m V, (T e.1 e.2.val : ℝ) := Finset.sum_le_sum (fun e _ => hw e)
    _ = (load m T V : ℝ) := by rw [Finset.sum_product]; unfold load; push_cast; rfl

end AG25C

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

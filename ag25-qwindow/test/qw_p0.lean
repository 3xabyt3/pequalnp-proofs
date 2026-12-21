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
# AG25 closure lemma, many tables in one DFS (namespace AG25M)

Appended after `Closure.lean` (uses `AG25C`).  `NK` integer tables `T k` (k < NK) are packed into one
table `TT d NK T` (field k of width `d + 1` holds `T k i j`); the row DFS `dfsM` is the one of
`AG25C.dfs`, but its bound test reads all NK column-restricted sums at once
(`x % KM` sums the 30 column fields, then a SWAR test: field k + (2^d - 1 - cap k) has bit d clear for
every k).  A branch is pruned only when every table is under its cap; a table that is under its cap
at a node stays so below it (the bound only decreases).  Result:
`∀ closed V, ∀ k < NK, load m (T k) V ≤ cap k`.
-/

namespace AG25M
open AG25C

/-- the NK tables packed into one: field `k` (width `d + 1`) of cell `(i, j)` is `T k i j` -/
def TT (d NK : ℕ) (T : ℕ → Fin 25 → ℕ → ℕ) (i : Fin 25) (j : ℕ) : ℕ :=
  pk (d + 1) (fun k => T k i j) NK

/-- the multi-table DFS (same shape as `AG25C.dfs`, SWAR bound test) -/
def dfsM (KM C H : ℕ) : List Ent → ℕ → ℕ → List ℕ → Bool :=
  @List.rec Ent (fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun E S _ => Nat.beq (((S &&& E) % KM + C) &&& H) 0)
    (fun e _ ih E S X =>
      cond (Nat.beq ((((S + e.R) &&& E) % KM + C) &&& H) 0) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true (ih (E &&& e.ez) (S + e.p) X)))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (ih E S (e.em :: X)))
            (ih E S X))))

/-- the conclusion: every table under its cap -/
def QM (m : List ℕ) (NK : ℕ) (cap : ℕ → ℕ) (T : ℕ → Fin 25 → ℕ → ℕ) (V : Finset (Fin 25)) : Prop :=
  ∀ k < NK, load m (T k) V ≤ cap k

/-- `AG25C.Sound` with an arbitrary conclusion `Q V` -/
def SoundP (m : List ℕ) (b : ℕ) (T : Fin 25 → ℕ → ℕ) (A F : Finset (Fin 25))
    (Q : Finset (Fin 25) → Prop) (rs : List Ent) (E S : ℕ) (X : List ℕ) : Prop :=
  WF m b T A F rs → ∀ I, Inv m b T A rs I E S X →
    ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) → I ⊆ V → V ⊆ I ∪ rowsF rs → Q V

/-- the instance data that the kernel checks once -/
structure Good (b d NK KM C H : ℕ) (cap : ℕ → ℕ) (T : ℕ → Fin 25 → ℕ → ℕ) : Prop where
  hKM : KM = 2 ^ b - 1
  htot : ∑ i : Fin 25, ∑ j ∈ Finset.range 30, TT d NK T i j < 2 ^ b - 1
  htotk : ∀ k < NK, ∑ i : Fin 25, ∑ j ∈ Finset.range 30, T k i j < 2 ^ d
  hC : C = pk (d + 1) (fun k => 2 ^ d - 1 - cap k) NK
  hH : H = pk (d + 1) (fun _ => 2 ^ d) NK

lemma pk_sum {ι : Type*} (c n : ℕ) (s : Finset ι) (h : ι → ℕ → ℕ) :
    ∑ x ∈ s, pk c (h x) n = pk c (fun k => ∑ x ∈ s, h x k) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pk_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, pk_add]
    apply pk_congr
    intro k _
    rw [Finset.sum_insert ha]

lemma lt_of_and_two_pow {u d : ℕ} (hu : u < 2 ^ (d + 1)) (h : u &&& 2 ^ d = 0) : u < 2 ^ d := by
  rw [Nat.and_two_pow] at h
  have hb : u.testBit d = false := by
    cases hh : u.testBit d
    · rfl
    · rw [hh] at h; simp at h
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with h1 | h1
  · rw [← h1]; exact hb
  · apply Nat.testBit_lt_two_pow
    calc u < 2 ^ (d + 1) := hu
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h1

/-- the SWAR bound test is sound -/
lemma check_sound {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    (hG : Good b d NK KM C H cap T) (I Rw : Finset (Fin 25)) (hd : Disjoint I Rw)
    (P : ℕ → Prop) [DecidablePred P]
    (hb : Nat.beq (((pk b (fun j => ∑ i ∈ I, TT d NK T i j + ∑ i ∈ Rw, TT d NK T i j) 30 &&&
      EX b P) % KM + C) &&& H) 0 = true) :
    ∀ k < NK, ∑ j ∈ Finset.range 30,
      (if P j then (∑ i ∈ I, T k i j + ∑ i ∈ Rw, T k i j) else 0) ≤ cap k := by
  have hb0 := Nat.eq_of_beq_eq_true hb
  rw [hG.hKM, bound_eval b _ _ (lt_of_le_of_lt (tot_le (TT d NK T) I Rw hd) hG.htot)] at hb0
  set L : ℕ → ℕ := fun k => ∑ j ∈ Finset.range 30,
      (if P j then (∑ i ∈ I, T k i j + ∑ i ∈ Rw, T k i j) else 0) with hL
  have hsum : (∑ j ∈ Finset.range 30,
      if P j then ∑ i ∈ I, TT d NK T i j + ∑ i ∈ Rw, TT d NK T i j else 0) = pk (d + 1) L NK := by
    rw [hL, ← pk_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hp : P j
    · simp only [hp, ↓reduceIte]
      unfold TT
      rw [pk_sum, pk_sum, pk_add]
    · simp only [hp, ↓reduceIte]
      exact (pk_zero _ _).symm
  have hLk : ∀ k < NK, L k < 2 ^ d := by
    intro k hk
    calc L k ≤ ∑ j ∈ Finset.range 30, (∑ i ∈ I, T k i j + ∑ i ∈ Rw, T k i j) := by
          apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
      _ ≤ _ := tot_le (T k) I Rw hd
      _ < _ := hG.htotk k hk
  rw [hsum, hG.hC, hG.hH, pk_add, pk_and] at hb0
  · intro k hk
    have h1 := pk_eq_zero (d + 1) NK _ hb0 k hk
    have h2 := hLk k hk
    have h3 : L k + (2 ^ d - 1 - cap k) < 2 ^ d := by
      apply lt_of_and_two_pow _ h1
      rw [pow_succ]; omega
    show L k ≤ cap k
    omega
  · intro k hk
    have h2 := hLk k hk
    show L k + (2 ^ d - 1 - cap k) < 2 ^ (d + 1)
    rw [pow_succ]; omega
  · intro k _
    show 2 ^ d < 2 ^ (d + 1)
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma bound_caseM {m : List ℕ} {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T) {rs : List Ent} {E S : ℕ} {X : List ℕ}
    (hwf : WF m b (TT d NK T) A F rs) {I} (hinv : Inv m b (TT d NK T) A rs I E S X)
    (hb : Nat.beq ((((S + Rof rs) &&& E) % KM + C) &&& H) 0 = true) :
    ∀ V : Finset (Fin 25), I ⊆ V → V ⊆ I ∪ rowsF rs → QM m NK cap T V := by
  intro V hIV hV k hk
  obtain ⟨hE, hS, hdis, -⟩ := hinv
  have hd : Disjoint I (rowsF rs) := Finset.disjoint_left.2 hdis
  rw [hE, hS, Rof_eq rs hwf, pk_add] at hb
  exact le_trans (load_le m (T k) I _ V hd hIV hV) (check_sound hG I _ hd _ hb k hk)

/-- one node (copy of `AG25C.node_sound` with conclusion `Q`) -/
lemma node_soundP {m b T A F} {Q : Finset (Fin 25) → Prop} (hpos : 0 < 2 ^ b - 1)
    (e : Ent) (rs : List Ent) (E S : ℕ) (X : List ℕ)
    (hin : e.fl = 2 ∨ anyZ (E &&& e.ez) X = true ∨ SoundP m b T A F Q rs (E &&& e.ez) (S + e.p) X)
    (hex : (e.fl = 0 ∧ E &&& e.em = 0) ∨
      SoundP m b T A F Q rs E S (cond (Nat.beq e.fl 0) (e.em :: X) X)) :
    SoundP m b T A F Q (e :: rs) E S X := by
  intro hwf I hinv V hcl hF hIV hV
  obtain ⟨hwf', ⟨hez, hem, hp, hfl0, hfl2⟩, hnr, -⟩ := WF_tail hwf
  obtain ⟨hE, hS, hdis, hX⟩ := hinv
  have hrI : e.r ∉ I := fun h => hdis _ h (by rw [rowsF_cons]; exact Finset.mem_insert_self _ _)
  have hcolV : ∀ j ∈ colsF m V, colP m I j.val := by
    intro j hj i hi
    exact (Finset.mem_filter.1 hj).2 i (hIV hi)
  by_cases hrV : e.r ∈ V
  · have hI'V : insert e.r I ⊆ V := Finset.insert_subset hrV hIV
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
  · have hV' : V ⊆ I ∪ rowsF rs := by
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

lemma Good.hpos {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    (hG : Good b d NK KM C H cap T) : 0 < 2 ^ b - 1 :=
  lt_of_le_of_lt (Nat.zero_le _) hG.htot

/-- one node of the multi-table tree -/
lemma nodeM {m : List ℕ} {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T)
    (e : Ent) (rs : List Ent) (E S : ℕ) (X : List ℕ)
    (hin : e.fl = 2 ∨ anyZ (E &&& e.ez) X = true ∨
      SoundP m b (TT d NK T) A F (QM m NK cap T) rs (E &&& e.ez) (S + e.p) X)
    (hex : (e.fl = 0 ∧ E &&& e.em = 0) ∨
      SoundP m b (TT d NK T) A F (QM m NK cap T) rs E S (cond (Nat.beq e.fl 0) (e.em :: X) X)) :
    SoundP m b (TT d NK T) A F (QM m NK cap T) (e :: rs) E S X :=
  node_soundP hG.hpos e rs E S X hin hex

/-- `dfsM = true` is sound -/
theorem mainM {m : List ℕ} {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T) :
    ∀ (rs : List Ent) (E S : ℕ) (X : List ℕ), dfsM KM C H rs E S X = true →
      SoundP m b (TT d NK T) A F (QM m NK cap T) rs E S X
  | [], E, S, X, h => by
    intro hwf I hinv V _ _ hIV hV
    apply bound_caseM hG hwf hinv _ V hIV hV
    have h' : Nat.beq (((S &&& E) % KM + C) &&& H) 0 = true := h
    simpa [Rof] using h'
  | e :: rs, E, S, X, h => by
    change cond (Nat.beq ((((S + e.R) &&& E) % KM + C) &&& H) 0) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true (dfsM KM C H rs (E &&& e.ez) (S + e.p) X)))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (dfsM KM C H rs E S (e.em :: X)))
            (dfsM KM C H rs E S X))) = true at h
    cases hb : Nat.beq ((((S + e.R) &&& E) % KM + C) &&& H) 0
    · rw [hb] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      apply nodeM hG
      · cases hf : Nat.beq e.fl 2
        · rw [hf] at h1
          cases ha : anyZ (E &&& e.ez) X
          · rw [ha] at h1
            exact Or.inr (Or.inr (mainM hG rs _ _ _ h1))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Nat.eq_of_beq_eq_true hf)
      · cases hf : Nat.beq e.fl 0
        · rw [hf] at h2
          exact Or.inr (mainM hG rs _ _ _ h2)
        · rw [hf] at h2
          cases hz : Nat.beq (E &&& e.em) 0
          · rw [hz] at h2
            exact Or.inr (mainM hG rs _ _ _ h2)
          · exact Or.inl ⟨Nat.eq_of_beq_eq_true hf, Nat.eq_of_beq_eq_true hz⟩
    · intro hwf I hinv V _ _ hIV hV
      apply bound_caseM hG hwf hinv _ V hIV hV
      have hR : Rof (e :: rs) = e.R := rfl
      rw [hR]
      exact hb

/-- root: from `SoundP` at the full list to the closed-set statement -/
theorem rootM {m : List ℕ} {b : ℕ} {T : Fin 25 → ℕ → ℕ} {A F : Finset (Fin 25)}
    {Q : Finset (Fin 25) → Prop} (D : List Ent) (E0 : ℕ)
    (hE0 : E0 = EX b (fun _ => True)) (hcov : ∀ i : Fin 25, i ∈ D.map Ent.r)
    (hwf : WF m b T A F D) (hs : SoundP m b T A F Q D E0 0 []) :
    ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) → Q V := by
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

end AG25M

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

/-!
# AG25 multi-table closure with a LOAD WINDOW (namespace AG25QW)

Appended after `Closure.lean` (AG25C), `multi_Closure.lean` (AG25M) and `MultiV.lean` (AG25V)
(all three unchanged).  The instance packs `NK + 1` tables in the SWAR word (`TV PR c (NK + 1)`):
tables `k < NK` are the real ones, table `NK` is the window table `Wq` with cap `cap NK = QCAP`.

`dfsQW` = `AG25M.dfsM` with two changes:
* inner nodes prune with the mask `HM` (bit d of the fields k < NK only): every real table is under
  its cap on every V below the node (the window table plays no part in pruning);
* a full leaf (V = I) accepts when the `HQ` bit (field NK) is set, i.e. `load Wq V > QCAP`, and
  otherwise runs the `HM` test.
Result (`rootQW`; `Q = QQ`):

    ∀ V closed, (∀ i ∈ F, i ∉ V) → load m (T NK) V ≤ cap NK → ∀ k < NK, load m (T k) V ≤ cap k.

`rootQW` also allows rows of `F` to be left out of the entry list and to stay CLOSURE rows (`L`, start
list `XL m b L` of excluded closure rows): `A = univ, F = {1}` is "V closed in the full sense and 1 ∉ V".
-/

namespace AG25QW
open AG25C AG25M AG25V

/-- selection mask: field `k` (width `d + 1`) is `2^d` when `sel k`, else 0 -/
def selM (d n : ℕ) (sel : ℕ → Prop) [DecidablePred sel] : ℕ :=
  pk (d + 1) (fun k => if sel k then 2 ^ d else 0) n

/-- start list of excluded closure rows -/
def XL (m : List ℕ) (b : ℕ) (L : List (Fin 25)) : List ℕ :=
  L.map (fun x => EX b (fun j => ¬ okN m x.val j))

/-- the q-window DFS (`HM`: real tables, `HQ`: the window table) -/
def dfsQW (KM C HM HQ : ℕ) : List Ent → ℕ → ℕ → List ℕ → Bool :=
  @List.rec Ent (fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun E S _ => cond (Nat.beq (((S &&& E) % KM + C) &&& HQ) 0)
      (Nat.beq (((S &&& E) % KM + C) &&& HM) 0) true)
    (fun e _ ih E S X =>
      cond (Nat.beq ((((S + e.R) &&& E) % KM + C) &&& HM) 0) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true (ih (E &&& e.ez) (S + e.p) X)))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (ih E S (e.em :: X)))
            (ih E S X))))

/-- the conclusion: window table `T NK` under `cap NK` → every real table under its cap -/
def QQ (m : List ℕ) (NK : ℕ) (cap : ℕ → ℕ) (T : ℕ → Fin 25 → ℕ → ℕ) (V : Finset (Fin 25)) : Prop :=
  load m (T NK) V ≤ cap NK → ∀ k < NK, load m (T k) V ≤ cap k

/-- the column-restricted sum that a SWAR field holds -/
def Lof (P : ℕ → Prop) [DecidablePred P] (I Rw : Finset (Fin 25)) (T : Fin 25 → ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range 30, if P j then (∑ i ∈ I, T i j + ∑ i ∈ Rw, T i j) else 0

lemma pk_zero_iff (w : ℕ) (n : ℕ) (f : ℕ → ℕ) : pk w f n = 0 ↔ ∀ j < n, f j = 0 := by
  constructor
  · exact pk_eq_zero w n f
  · intro h
    rw [pk_congr w n h]
    exact pk_zero w n

/-- the SWAR word, field by field -/
lemma fields_eq {b d NT KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    (hG : Good b d NT KM C H cap T) (I Rw : Finset (Fin 25)) (hd : Disjoint I Rw)
    (P : ℕ → Prop) [DecidablePred P] :
    (pk b (fun j => ∑ i ∈ I, TT d NT T i j + ∑ i ∈ Rw, TT d NT T i j) 30 &&& EX b P) % KM + C =
      pk (d + 1) (fun k => Lof P I Rw (T k) + (2 ^ d - 1 - cap k)) NT := by
  rw [hG.hKM, bound_eval b _ _ (lt_of_le_of_lt (tot_le (TT d NT T) I Rw hd) hG.htot)]
  have hsum : (∑ j ∈ Finset.range 30,
      if P j then ∑ i ∈ I, TT d NT T i j + ∑ i ∈ Rw, TT d NT T i j else 0) =
        pk (d + 1) (fun k => Lof P I Rw (T k)) NT := by
    unfold Lof
    rw [← pk_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hp : P j
    · simp only [hp, ↓reduceIte]
      unfold TT
      rw [pk_sum, pk_sum, pk_add]
    · simp only [hp, ↓reduceIte]
      exact (pk_zero _ _).symm
  rw [hsum, hG.hC, pk_add]

lemma Lof_lt {b d NT KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    (hG : Good b d NT KM C H cap T) (I Rw : Finset (Fin 25)) (hd : Disjoint I Rw)
    (P : ℕ → Prop) [DecidablePred P] : ∀ k < NT, Lof P I Rw (T k) < 2 ^ d := by
  intro k hk
  calc Lof P I Rw (T k) ≤ ∑ j ∈ Finset.range 30, (∑ i ∈ I, T k i j + ∑ i ∈ Rw, T k i j) := by
        unfold Lof
        apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
    _ ≤ _ := tot_le (T k) I Rw hd
    _ < _ := hG.htotk k hk

/-- a selected SWAR test is exactly "every selected table is under its cap" -/
lemma sel_test {b d NT KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    (hG : Good b d NT KM C H cap T) (I Rw : Finset (Fin 25)) (hd : Disjoint I Rw)
    (P : ℕ → Prop) [DecidablePred P] (sel : ℕ → Prop) [DecidablePred sel] :
    ((pk b (fun j => ∑ i ∈ I, TT d NT T i j + ∑ i ∈ Rw, TT d NT T i j) 30 &&& EX b P) % KM + C) &&&
      selM d NT sel = 0 ↔ ∀ k < NT, sel k → Lof P I Rw (T k) ≤ cap k := by
  have hL := Lof_lt hG I Rw hd P
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
  rw [fields_eq hG I Rw hd P, selM, pk_and, pk_zero_iff]
  · constructor
    · intro h k hk hs
      have h1 := h k hk
      simp only [hs, ↓reduceIte] at h1
      have h2 := hL k hk
      have h3 : Lof P I Rw (T k) + (2 ^ d - 1 - cap k) < 2 ^ d :=
        lt_of_and_two_pow (by omega) h1
      omega
    · intro h k hk
      by_cases hs : sel k
      · simp only [hs, ↓reduceIte]
        have h3 := h k hk hs
        have h2 := hL k hk
        have h4 : Lof P I Rw (T k) + (2 ^ d - 1 - cap k) < 2 ^ d := by omega
        rw [Nat.and_two_pow, Nat.testBit_lt_two_pow h4]
        simp
      · simp only [hs, ↓reduceIte, Nat.and_zero]
  · intro k hk
    have h2 := hL k hk
    show Lof P I Rw (T k) + (2 ^ d - 1 - cap k) < 2 ^ (d + 1)
    omega
  · intro k _
    show (if sel k then 2 ^ d else 0) < 2 ^ (d + 1)
    have hp := Nat.two_pow_pos d
    split_ifs <;> omega

/-- at a full leaf the field is the load itself -/
lemma Lof_leaf (m : List ℕ) (T : Fin 25 → ℕ → ℕ) (I : Finset (Fin 25)) :
    Lof (colP m I) I (rowsF ([] : List Ent)) T = load m T I := by
  have h0 : rowsF ([] : List Ent) = ∅ := by simp [rowsF]
  unfold Lof load
  rw [h0]
  simp only [Finset.sum_empty, add_zero]
  rw [Finset.sum_comm (s := I), Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun j => if colP m I j then ∑ i ∈ I, T i j else 0) 30]

/-- an inner prune: every real table under its cap below the node -/
lemma bound_caseQ {m : List ℕ} {b d NK KM C H HM : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d (NK + 1) KM C H cap T)
    (hHM : HM = selM d (NK + 1) (fun k => k < NK)) {rs : List Ent} {E S : ℕ} {X : List ℕ}
    (hwf : WF m b (TT d (NK + 1) T) A F rs) {I} (hinv : Inv m b (TT d (NK + 1) T) A rs I E S X)
    (hb : Nat.beq ((((S + Rof rs) &&& E) % KM + C) &&& HM) 0 = true) :
    ∀ V : Finset (Fin 25), I ⊆ V → V ⊆ I ∪ rowsF rs → QQ m NK cap T V := by
  intro V hIV hV _ k hk
  obtain ⟨hE, hS, hdis, -⟩ := hinv
  have hd : Disjoint I (rowsF rs) := Finset.disjoint_left.2 hdis
  have hb0 := Nat.eq_of_beq_eq_true hb
  rw [hE, hS, Rof_eq rs hwf, pk_add, hHM, sel_test hG I _ hd] at hb0
  exact le_trans (load_le m (T k) I _ V hd hIV hV) (hb0 k (by omega) hk)

/-- a full leaf: V = I; window bit set → load Wq V > QCAP, else the real-table test -/
lemma leafQ {m : List ℕ} {b d NK KM C H HM HQ : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d (NK + 1) KM C H cap T)
    (hHM : HM = selM d (NK + 1) (fun k => k < NK)) (hHQ : HQ = selM d (NK + 1) (fun k => k = NK))
    (E S : ℕ) (X : List ℕ)
    (h : cond (Nat.beq (((S &&& E) % KM + C) &&& HQ) 0)
      (Nat.beq (((S &&& E) % KM + C) &&& HM) 0) true = true) :
    SoundP m b (TT d (NK + 1) T) A F (QQ m NK cap T) [] E S X := by
  intro hwf I hinv V _ _ hIV hV hq
  have hVI : V = I := by
    apply Finset.Subset.antisymm _ hIV
    intro v hv
    simpa [rowsF] using hV hv
  obtain ⟨hE, hS, hdis, -⟩ := hinv
  have hd : Disjoint I (rowsF ([] : List Ent)) := Finset.disjoint_left.2 hdis
  have hS' : S = pk b (fun j => ∑ i ∈ I, TT d (NK + 1) T i j +
      ∑ i ∈ rowsF ([] : List Ent), TT d (NK + 1) T i j) 30 := by
    rw [hS]; simp [rowsF]
  subst hVI
  cases hq0 : Nat.beq (((S &&& E) % KM + C) &&& HQ) 0
  · exfalso
    have hne : ¬ (((S &&& E) % KM + C) &&& HQ = 0) := by
      intro h0
      rw [h0] at hq0
      exact absurd hq0 (by decide)
    rw [hE, hS', hHQ, sel_test hG V _ hd] at hne
    apply hne
    intro k hk hkq
    subst hkq
    rw [Lof_leaf]
    exact hq
  · rw [hq0] at h
    intro k hk
    have hb0 := Nat.eq_of_beq_eq_true h
    rw [hE, hS', hHM, sel_test hG V _ hd] at hb0
    have := hb0 k (by omega) hk
    rw [Lof_leaf] at this
    exact this

/-- one node: `AG25M.node_soundP` for this conclusion (named for the generated leaf theorems) -/
lemma nodeQ {m : List ℕ} {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d (NK + 1) KM C H cap T)
    (e : Ent) (rs : List Ent) (E S : ℕ) (X : List ℕ)
    (hin : e.fl = 2 ∨ anyZ (E &&& e.ez) X = true ∨
      SoundP m b (TT d (NK + 1) T) A F (QQ m NK cap T) rs (E &&& e.ez) (S + e.p) X)
    (hex : (e.fl = 0 ∧ E &&& e.em = 0) ∨
      SoundP m b (TT d (NK + 1) T) A F (QQ m NK cap T) rs E S (cond (Nat.beq e.fl 0) (e.em :: X) X)) :
    SoundP m b (TT d (NK + 1) T) A F (QQ m NK cap T) (e :: rs) E S X :=
  node_soundP hG.hpos e rs E S X hin hex

/-- `dfsQW = true` is sound -/
theorem mainQW {m : List ℕ} {b d NK KM C H HM HQ : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d (NK + 1) KM C H cap T)
    (hHM : HM = selM d (NK + 1) (fun k => k < NK)) (hHQ : HQ = selM d (NK + 1) (fun k => k = NK)) :
    ∀ (rs : List Ent) (E S : ℕ) (X : List ℕ), dfsQW KM C HM HQ rs E S X = true →
      SoundP m b (TT d (NK + 1) T) A F (QQ m NK cap T) rs E S X
  | [], E, S, X, h => leafQ hG hHM hHQ E S X h
  | e :: rs, E, S, X, h => by
    change cond (Nat.beq ((((S + e.R) &&& E) % KM + C) &&& HM) 0) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true (dfsQW KM C HM HQ rs (E &&& e.ez) (S + e.p) X)))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (dfsQW KM C HM HQ rs E S (e.em :: X)))
            (dfsQW KM C HM HQ rs E S X))) = true at h
    cases hb : Nat.beq ((((S + e.R) &&& E) % KM + C) &&& HM) 0
    · rw [hb] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine nodeQ hG e rs E S X ?_ ?_
      · cases hf : Nat.beq e.fl 2
        · rw [hf] at h1
          cases ha : anyZ (E &&& e.ez) X
          · rw [ha] at h1
            exact Or.inr (Or.inr (mainQW hG hHM hHQ rs _ _ _ h1))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Nat.eq_of_beq_eq_true hf)
      · cases hf : Nat.beq e.fl 0
        · rw [hf] at h2
          exact Or.inr (mainQW hG hHM hHQ rs _ _ _ h2)
        · rw [hf] at h2
          cases hz : Nat.beq (E &&& e.em) 0
          · rw [hz] at h2
            exact Or.inr (mainQW hG hHM hHQ rs _ _ _ h2)
          · exact Or.inl ⟨Nat.eq_of_beq_eq_true hf, Nat.eq_of_beq_eq_true hz⟩
    · intro hwf I hinv V _ _ hIV hV
      apply bound_caseQ hG hHM hwf hinv _ V hIV hV
      have hR : Rof (e :: rs) = e.R := rfl
      rw [hR]
      exact hb

/-- root: rows of `F` either in the entry list (forced out, `fl = 2`) or left out of it; the rows
`L` (left out, closure rows of `A`) start as excluded closure rows -/
theorem rootQW {m : List ℕ} {b : ℕ} {T : Fin 25 → ℕ → ℕ} {A F : Finset (Fin 25)}
    {Q : Finset (Fin 25) → Prop} (D : List Ent) (E0 : ℕ) (L : List (Fin 25))
    (hE0 : E0 = EX b (fun _ => True)) (hcov : ∀ i : Fin 25, i ∈ D.map Ent.r ∨ i ∈ F)
    (hL : ∀ x ∈ L, x ∈ A ∧ x ∉ rowsF D)
    (hwf : WF m b T A F D) (hs : SoundP m b T A F Q D E0 0 (XL m b L)) :
    ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) → Q V := by
  intro V hcl hF
  apply hs hwf ∅ ?_ V hcl hF (Finset.empty_subset _)
  · intro v hv
    rcases hcov v with h | h
    · have : v ∈ rowsF D := by simpa [rowsF] using h
      simpa using this
    · exact absurd hv (hF v h)
  · refine ⟨?_, ?_, by simp, ?_⟩
    · rw [hE0]; apply EX_congr
      intro j
      exact ⟨fun _ i hi => absurd hi (by simp), fun _ => trivial⟩
    · simp [pk_zero]
    · intro em hem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hem
      exact ⟨x, (hL x hx).1, by simp, (hL x hx).2, rfl⟩

/-- glue helper: a table dominated by the indicator of a cell set `s` has load ≤ |s ∩ V × cols V| -/
lemma load_le_card (m : List ℕ) (T : Fin 25 → ℕ → ℕ) (s : Finset (Fin 25 × Fin 30))
    (hT : ∀ (i : Fin 25) (j : Fin 30), T i j.val ≤ if (i, j) ∈ s then 1 else 0)
    (V : Finset (Fin 25)) : load m T V ≤ (s ∩ V ×ˢ colsF m V).card := by
  unfold load
  have hs : (s ∩ V ×ˢ colsF m V) = (V ×ˢ colsF m V).filter (· ∈ s) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_filter]; exact and_comm
  rw [hs, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact hT i j

end AG25QW

-- check the leaf theorems one at a time (kernel memory is per theorem; parallel leaves add up)
set_option Elab.async false

namespace Q0
open AG25C AG25M AG25V AG25QW

def m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
set_option maxRecDepth 100000
def c : ℕ := 10
def NK : ℕ := 1
def d : ℕ := 20
def b : ℕ := 63
def P0 : ℕ := 0x1000e0000000000_0000000000000000_040038a000000000_0800420000000000_0000000000000000_0000000000000000_0000000000000000_8005f40000000001_0000000000000000_0000000000000000_0000000000000008_0058800000000010_001c800000000020_0056000000000000_0000000000000080_04c4000000000100_08f0000000000000_0000000000000400_3920000000000000_0000000000001000_6800000000000000_0000000000000000_0000000000008005_7400000000000000_0000000000000000_0000000000040020_0000000000000000_000000000010006e_8000000000000000
def P1 : ℕ := 0
def P2 : ℕ := 0x100083000000000_02001e4000000000_0400136000000000_0000000000000000_0000000000000000_2000a10000000000_4000d60000000000_0000000000000001_0008e00000000000_0000000000000004_0038e00000000000_0000000000000000_0000000000000020_0000000000000040_007c000000000080_0000000000000000_0000000000000000_0000000000000400_0d00000000000000_0000000000001000_e980000000002000_f700000000000000_0000000000008006_bc00000000010011_880000000002000d_4000000000000000_0000000000000000_0000000000100000_00000000002000c0
def P3 : ℕ := 0x8004d8000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000001_0007c00000000000_0000000000000004_001d600000000000_0000000000000000_0000000000000020_0191000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000400_4cc0000000000800_3e40000000000000_0000000000000000_0000000000000000_0000000000008002_4800000000000000_0000000000000000_0000000000000000_000000000008006b_c000000000100082_8000000000000000
def P4 : ℕ := 0x1000c9000000000_0200105000000000_0400062000000000_0000000000000000_0000000000000000_0000000000000000_4000320000000000_8005440000000001_0002a80000000000_0000000000000000_0000000000000000_0000000000000010_004b800000000020_0000000000000040_0262000000000000_0000000000000000_0000000000000200_0690000000000400_0000000000000000_0000000000000000_0000000000002001_bc00000000004003_8000000000008006_cc00000000010014_a000000000000000_0000000000000000_0000000000080041_8000000000100000_0000000000200092
def P5 : ℕ := 0x100000000000000_0000000000000000_040029a000000000_0000000000000000_1000000000000000_0000000000000000_0000000000000000_8000000000000000_0000000000000002_001d100000000000_0000000000000008_005fc00000000000_0000000000000020_0108000000000040_058a000000000080_0b48000000000000_0000000000000000_0000000000000400_0000000000000800_5640000000000000_0000000000000000_0000000000000000_0000000000008000_0000000000010000_0000000000000000_0000000000040000_0000000000000000_0000000000100085_8000000000000000
def P6 : ℕ := 0x1000d1800000000_0000000000000000_040028c000000000_0000000000000000_1000970000000000_0000000000000000_0000000000000000_0000000000000001_0000000000000002_000ab00000000000_0000000000000000_0000000000000010_0052800000000020_0197000000000040_0202000000000000_0000000000000100_0a50000000000000_0000000000000400_48e0000000000800_6180000000001000_0000000000000000_0000000000000000_0000000000008001_fc00000000000000_0000000000000000_0000000000040031_6000000000000000_0000000000000000_0000000000200069
def P7 : ℕ := 0x1000908000000000_0000000000000000_0000000000000000_0000000000000001_0004380000000000_0000000000000000_0000000000000008_003e000000000000_0000000000000020_0223000000000000_0000000000000000_0000000000000100_0480000000000000_0000000000000400_2cc0000000000000_0000000000000000_0000000000002000_a200000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000040031_a000000000000000_0000000000100113_0000000000000000
def P8 : ℕ := 0x1000c4800000000_0200000000000000_0400000000000000_0000000000000000_1000718000000000_0000000000000000_4000000000000000_8006c00000000001_0001a80000000002_0012100000000004_0014a00000000008_0029c00000000010_0099000000000020_0000000000000000_0000000000000080_0000000000000100_0a88000000000200_0050000000000000_0000000000000800_1300000000001000_3b00000000002000_7800000000000000_0000000000008000_0000000000010000_0000000000020015_7000000000000000_0000000000080057_8000000000100000_0000000000200000
def P9 : ℕ := 0x100000000000000_020014f000000000_040007a000000000_0000000000000000_1000000000000000_2001750000000000_40007e0000000000_8000000000000001_0005500000000000_0000000000000004_0000000000000008_0069400000000010_00cd800000000000_0000000000000040_02bc000000000080_0730000000000100_08a0000000000000_0000000000000400_0000000000000800_53c0000000001000_4200000000000000_0000000000004002_9800000000008000_0000000000010000_0000000000000000_0000000000040000_0000000000080000_0000000000100031_8000000000200105
def P10 : ℕ := 0x100091800000000_0200154000000000_0000000000000000_0000000000000000_1000000000000000_2001620000000000_4000880000000000_0000000000000001_0000000000000000_0000000000000000_0000000000000000_0000000000000010_0029000000000020_0028000000000040_021a000000000080_0000000000000000_0000000000000200_2140000000000000_0000000000000000_0000000000001000_c900000000000000_0000000000004004_1200000000008002_0000000000010009_d80000000002001e_c000000000000000_0000000000080067_400000000010005b_8000000000000000
def P11 : ℕ := 0x100000000000000_02001a1000000000_0000000000000000_0000000000000000_1000000000000000_20028a0000000000_0000000000000000_8000000000000001_0006900000000000_0000000000000004_0000000000000000_0000000000000010_00ae800000000020_0063000000000000_0000000000000080_0580000000000000_0000000000000000_0000000000000400_0000000000000000_0000000000000000_0000000000002002_0900000000004004_1a00000000008000_0000000000010000_0000000000020026_f000000000000000_0000000000080000_0000000000000000_000000000020003f
def P12 : ℕ := 0x10000c800000000_020014a000000000_0000000000000000_08003e0000000000_1000000000000000_0000000000000000_4001b40000000000_8000000000000001_0000700000000002_000f100000000004_0009e00000000008_0017800000000010_0060800000000000_0000000000000040_0000000000000080_0038000000000000_0000000000000200_1930000000000400_0c00000000000800_0b00000000001000_1f00000000002000_5c00000000004000_7e00000000008001_5800000000000000_0000000000020013_500000000004002a_a000000000000000_0000000000100061_80000000002000d2
def P13 : ℕ := 0x1000c4800000000_0000000000000000_0000000000000000_08004b0000000000_1000f88000000000_0000000000000000_0000000000000000_8004340000000001_0004080000000000_0000000000000000_0000000000000008_005d000000000000_0000000000000020_0036000000000040_01b4000000000000_0000000000000100_0620000000000000_0000000000000400_4840000000000800_3bc0000000001000_0f80000000000000_0000000000000000_0000000000000000_0000000000010009_a800000000000000_0000000000000000_0000000000000000_000000000010001a_0000000000200000
def P14 : ℕ := 0x100000000000000_0200141000000000_0000000000000000_0800364000000000_1000000000000000_20020d0000000000_4001da0000000000_8000000000000000_0000000000000002_0013200000000004_0000000000000000_0000000000000010_0098800000000020_0112000000000040_0328000000000080_0410000000000100_0d20000000000200_0a40000000000400_0000000000000000_0000000000001000_bb80000000002000_3600000000000000_0000000000008000_0000000000010000_0000000000000000_0000000000040000_0000000000080000_0000000000100000_000000000020010c
def P15 : ℕ := 0x100000000000000_0000000000000000_0400220000000000_0000000000000000_1000000000000000_2002570000000000_0000000000000000_8000000000000001_0000000000000000_0000000000000004_0000000000000000_0000000000000010_009d800000000000_0000000000000040_059a000000000000_0000000000000000_0000000000000200_1c80000000000400_0000000000000000_0000000000001000_ae80000000002001_9400000000000000_0000000000008000_0000000000010000_0000000000020017_7000000000000000_0000000000080000_0000000000100034_8000000000000000
def P16 : ℕ := 0x100000000000000_0000000000000000_0400192000000000_08001f4000000000_1000000000000000_0000000000000000_4000000000000000_8000000000000001_0004380000000002_0023900000000004_0000000000000008_005a400000000000_0000000000000020_0024000000000040_0270000000000080_07c8000000000100_0dd0000000000200_19e0000000000400_0000000000000000_0000000000001000_9880000000000000_0000000000004003_4a00000000008000_0000000000010000_0000000000020004_3000000000040000_0000000000080000_0000000000000000_000000000020018e
def P17 : ℕ := 0x1000d1000000000_0000000000000000_04000b2000000000_0800280000000000_10000f8000000000_2000220000000000_4001e00000000000_8005280000000001_0002900000000000_0000000000000004_002be00000000000_0000000000000010_002e000000000020_0000000000000040_016e000000000080_0614000000000100_05f0000000000200_0d40000000000000_0000000000000800_2380000000000000_0000000000002000_0300000000004000_5200000000008000_b80000000001000b_4000000000020016_2000000000040023_2000000000000000_0000000000100038_0000000000200114
def P18 : ℕ := 0x100031000000000_0000000000000000_04000be000000000_08008e8000000000_1000000000000000_2000940000000000_4001e60000000000_8003680000000000_0000000000000002_0012b00000000000_0000000000000008_0027400000000010_0000000000000020_0000000000000040_0094000000000080_021c000000000100_0778000000000000_0000000000000400_0000000000000800_7e80000000001000_5280000000002000_8300000000004001_3c00000000008000_7400000000000000_0000000000020009_8000000000000000_000000000008000a_000000000010006b_000000000020016f
def P19 : ℕ := 0x1000e4000000000_0000000000000000_0400082000000000_0800018000000000_1000000000000000_20010a0000000000_4001d80000000000_0000000000000001_0000000000000002_000f100000000004_002dc00000000008_003ac00000000010_002e800000000020_0037000000000000_0000000000000080_0000000000000000_0000000000000200_09a0000000000400_0000000000000800_3880000000001000_4600000000002000_df00000000004000_e800000000000000_0000000000010006_a000000000000000_0000000000040019_0000000000080042_4000000000100003_0000000000200046
def P20 : ℕ := 0x2000c7000000000_040012e000000000_08004e4000000000_1000000000000000_0000000000000000_4002de0000000000_8002540000000001_0003500000000002_000b100000000004_0015000000000000_0000000000000010_003e000000000020_0013000000000040_001a000000000080_0000000000000100_0478000000000000_0000000000000400_0000000000000800_1340000000001000_8580000000002000_3a00000000004000_7600000000000000_0000000000010008_d000000000020000_0000000000040034_a000000000080042_c000000000100000_0000000000000000
def P21 : ℕ := 0x20001d000000000_0400200000000000_0800000000000000_1000000000000000_2001100000000000_4002de0000000000_8004400000000001_0005600000000000_0000000000000000_0000000000000008_004e800000000010_0000000000000020_0000000000000040_017c000000000080_0328000000000000_0000000000000200_16a0000000000400_0f00000000000800_27c0000000001000_3680000000002000_5100000000000000_0000000000008000_0000000000010008_0800000000020008_b00000000004001f_2000000000080057_0000000000000000_0000000000200162
def P22 : ℕ := 0x200171000000000_040034c000000000_0000000000000000_10002f8000000000_2001eb0000000000_4001b80000000000_80064c0000000000_0000000000000000_0000000000000004_0025600000000000_0000000000000010_0021000000000020_00dc000000000000_0000000000000000_0000000000000000_0000000000000200_1350000000000400_0000000000000000_0000000000001000_2900000000000000_0000000000004004_1a00000000008004_300000000001000e_7000000000020011_e000000000000000_0000000000000000_0000000000100019_8000000000200000
def P23 : ℕ := 0x400416000000000_08005cc000000000_1000ba8000000000_0000000000000000_0000000000000000_0000000000000001_0008100000000002_0019f00000000000_0000000000000008_000a800000000010_00e9000000000000_0000000000000040_008e000000000080_016c000000000100_0748000000000000_0000000000000400_3180000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000008001_8400000000010003_6800000000000000_0000000000000000_0000000000000000_000000000010008b_80000000002000f6
def P24 : ℕ := 0x20016b000000000_04000c8000000000_0000000000000000_1000000000000000_20016b0000000000_0000000000000000_8005cc0000000001_000a580000000000_0000000000000004_0030e00000000000_0000000000000000_0000000000000020_0097000000000040_01d8000000000080_0000000000000000_0000000000000200_0b30000000000000_0000000000000000_0000000000001000_9880000000002001_d400000000004002_be00000000008000_f800000000000000_0000000000000000_0000000000000000_0000000000080037_c000000000100073_0000000000200199
def PR : List ℕ := [P0,P1,P2,P3,P4,P5,P6,P7,P8,P9,P10,P11,P12,P13,P14,P15,P16,P17,P18,P19,P20,P21,P22,P23,P24]
/-- table k (k < NK); table NK is the window table `Wq` -/
abbrev T : ℕ → Fin 25 → ℕ → ℕ := TV PR c (NK + 1)
/-- the window table -/
abbrev Wq : Fin 25 → ℕ → ℕ := T NK
def capL : List ℕ := [10000,50]
/-- cap of table k; `cap NK = QCAP` -/
def cap (k : ℕ) : ℕ := capL.getD k 0
def QCAP : ℕ := 50
theorem hQCAP : cap NK = QCAP := by decide +kernel
def A : Finset (Fin 25) := Finset.univ
def F : Finset (Fin 25) := {1}
def Lout : List (Fin 25) := [1]
def KM : ℕ := 0x7fffffffffffffff
def C : ℕ := 0x1fff9afd8ef
def H : ℕ := 0x20000100000
def HM : ℕ := 1048576
def HQ : ℕ := 0x20000000000
def G : ℕ := guardR c (c + 11) (NK + 1 + 1)
def E0 : ℕ := EX b (fun _ => True)
def R23 : ℕ := P7
def R22 : ℕ := P3 + R23
def R21 : ℕ := P12 + R22
def R20 : ℕ := P20 + R21
def R19 : ℕ := P8 + R20
def R18 : ℕ := P5 + R19
def R17 : ℕ := P15 + R18
def R16 : ℕ := P19 + R17
def R15 : ℕ := P13 + R16
def R14 : ℕ := P11 + R15
def R13 : ℕ := P23 + R14
def R12 : ℕ := P6 + R13
def R11 : ℕ := P18 + R12
def R10 : ℕ := P9 + R11
def R9 : ℕ := P4 + R10
def R8 : ℕ := P0 + R9
def R7 : ℕ := P14 + R8
def R6 : ℕ := P2 + R7
def R5 : ℕ := P21 + R6
def R4 : ℕ := P16 + R5
def R3 : ℕ := P17 + R4
def R2 : ℕ := P10 + R3
def R1 : ℕ := P24 + R2
def R0 : ℕ := P22 + R1
def e0 : Ent := ⟨22, 0, EX b (fun j => okN m 22 j), EX b (fun j => ¬ okN m 22 j), P22, R0⟩
def e1 : Ent := ⟨24, 0, EX b (fun j => okN m 24 j), EX b (fun j => ¬ okN m 24 j), P24, R1⟩
def e2 : Ent := ⟨10, 0, EX b (fun j => okN m 10 j), EX b (fun j => ¬ okN m 10 j), P10, R2⟩
def e3 : Ent := ⟨17, 0, EX b (fun j => okN m 17 j), EX b (fun j => ¬ okN m 17 j), P17, R3⟩
def e4 : Ent := ⟨16, 0, EX b (fun j => okN m 16 j), EX b (fun j => ¬ okN m 16 j), P16, R4⟩
def e5 : Ent := ⟨21, 0, EX b (fun j => okN m 21 j), EX b (fun j => ¬ okN m 21 j), P21, R5⟩
def e6 : Ent := ⟨2, 0, EX b (fun j => okN m 2 j), EX b (fun j => ¬ okN m 2 j), P2, R6⟩
def e7 : Ent := ⟨14, 0, EX b (fun j => okN m 14 j), EX b (fun j => ¬ okN m 14 j), P14, R7⟩
def e8 : Ent := ⟨0, 0, EX b (fun j => okN m 0 j), EX b (fun j => ¬ okN m 0 j), P0, R8⟩
def e9 : Ent := ⟨4, 0, EX b (fun j => okN m 4 j), EX b (fun j => ¬ okN m 4 j), P4, R9⟩
def e10 : Ent := ⟨9, 0, EX b (fun j => okN m 9 j), EX b (fun j => ¬ okN m 9 j), P9, R10⟩
def e11 : Ent := ⟨18, 0, EX b (fun j => okN m 18 j), EX b (fun j => ¬ okN m 18 j), P18, R11⟩
def e12 : Ent := ⟨6, 0, EX b (fun j => okN m 6 j), EX b (fun j => ¬ okN m 6 j), P6, R12⟩
def e13 : Ent := ⟨23, 0, EX b (fun j => okN m 23 j), EX b (fun j => ¬ okN m 23 j), P23, R13⟩
def e14 : Ent := ⟨11, 0, EX b (fun j => okN m 11 j), EX b (fun j => ¬ okN m 11 j), P11, R14⟩
def e15 : Ent := ⟨13, 0, EX b (fun j => okN m 13 j), EX b (fun j => ¬ okN m 13 j), P13, R15⟩
def e16 : Ent := ⟨19, 0, EX b (fun j => okN m 19 j), EX b (fun j => ¬ okN m 19 j), P19, R16⟩
def e17 : Ent := ⟨15, 0, EX b (fun j => okN m 15 j), EX b (fun j => ¬ okN m 15 j), P15, R17⟩
def e18 : Ent := ⟨5, 0, EX b (fun j => okN m 5 j), EX b (fun j => ¬ okN m 5 j), P5, R18⟩
def e19 : Ent := ⟨8, 0, EX b (fun j => okN m 8 j), EX b (fun j => ¬ okN m 8 j), P8, R19⟩
def e20 : Ent := ⟨20, 0, EX b (fun j => okN m 20 j), EX b (fun j => ¬ okN m 20 j), P20, R20⟩
def e21 : Ent := ⟨12, 0, EX b (fun j => okN m 12 j), EX b (fun j => ¬ okN m 12 j), P12, R21⟩
def e22 : Ent := ⟨3, 0, EX b (fun j => okN m 3 j), EX b (fun j => ¬ okN m 3 j), P3, R22⟩
def e23 : Ent := ⟨7, 0, EX b (fun j => okN m 7 j), EX b (fun j => ¬ okN m 7 j), P7, R23⟩
def D24 : List Ent := []
def D23 : List Ent := e23 :: D24
def D22 : List Ent := e22 :: D23
def D21 : List Ent := e21 :: D22
def D20 : List Ent := e20 :: D21
def D19 : List Ent := e19 :: D20
def D18 : List Ent := e18 :: D19
def D17 : List Ent := e17 :: D18
def D16 : List Ent := e16 :: D17
def D15 : List Ent := e15 :: D16
def D14 : List Ent := e14 :: D15
def D13 : List Ent := e13 :: D14
def D12 : List Ent := e12 :: D13
def D11 : List Ent := e11 :: D12
def D10 : List Ent := e10 :: D11
def D9 : List Ent := e9 :: D10
def D8 : List Ent := e8 :: D9
def D7 : List Ent := e7 :: D8
def D6 : List Ent := e6 :: D7
def D5 : List Ent := e5 :: D6
def D4 : List Ent := e4 :: D5
def D3 : List Ent := e3 :: D4
def D2 : List Ent := e2 :: D3
def D1 : List Ent := e1 :: D2
def D0 : List Ent := e0 :: D1
abbrev SW : List Ent → ℕ → ℕ → List ℕ → Prop := SoundP m b (TT d (NK + 1) T) A F (QQ m NK cap T)

theorem hG : Good b d (NK + 1) KM C H cap T :=
  good_of PR c (NK + 1) b d KM C H cap (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem hHM : HM = selM d (NK + 1) (fun k => k < NK) := by decide +kernel
theorem hHQ : HQ = selM d (NK + 1) (fun k => k = NK) := by decide +kernel
theorem hcov : ∀ i : Fin 25, i ∈ D0.map Ent.r ∨ i ∈ F := by decide +kernel
theorem hLout : ∀ x ∈ Lout, x ∈ A ∧ x ∉ rowsF D0 := by decide +kernel
theorem hwf : WF m b (TT d (NK + 1) T) A F D0 :=
  wf_of m PR c (NK + 1) b d G A F D0 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

def E_proot : ℕ := E0
def S_proot : ℕ := 0
def X_proot : List ℕ := XL m b Lout
def E_p1 : ℕ := E_proot &&& e0.ez
def S_p1 : ℕ := S_proot + e0.p
def X_p1 : List ℕ := X_proot
def E_p11 : ℕ := E_p1 &&& e1.ez
def S_p11 : ℕ := S_p1 + e1.p
def X_p11 : List ℕ := X_p1
def E_p111 : ℕ := E_p11 &&& e2.ez
def S_p111 : ℕ := S_p11 + e2.p
def X_p111 : List ℕ := X_p11
set_option maxHeartbeats 0 in
-- 8259 nodes
theorem s_p111 : SW D3 E_p111 S_p111 X_p111 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p110 : ℕ := E_p11
def S_p110 : ℕ := S_p11
def X_p110 : List ℕ := cond (Nat.beq e2.fl 0) (e2.em :: X_p11) X_p11
set_option maxHeartbeats 0 in
-- 19969 nodes
theorem s_p110 : SW D3 E_p110 S_p110 X_p110 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p11 : SW D2 E_p11 S_p11 X_p11 :=
  nodeQ hG e2 D3 E_p11 S_p11 X_p11
    (Or.inr (Or.inr s_p111))
    (Or.inr s_p110)
def E_p10 : ℕ := E_p1
def S_p10 : ℕ := S_p1
def X_p10 : List ℕ := cond (Nat.beq e1.fl 0) (e1.em :: X_p1) X_p1
def E_p101 : ℕ := E_p10 &&& e2.ez
def S_p101 : ℕ := S_p10 + e2.p
def X_p101 : List ℕ := X_p10
def E_p1011 : ℕ := E_p101 &&& e3.ez
def S_p1011 : ℕ := S_p101 + e3.p
def X_p1011 : List ℕ := X_p101
set_option maxHeartbeats 0 in
-- 7202 nodes
theorem s_p1011 : SW D4 E_p1011 S_p1011 X_p1011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p1010 : ℕ := E_p101
def S_p1010 : ℕ := S_p101
def X_p1010 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p101) X_p101
set_option maxHeartbeats 0 in
-- 13001 nodes
theorem s_p1010 : SW D4 E_p1010 S_p1010 X_p1010 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p101 : SW D3 E_p101 S_p101 X_p101 :=
  nodeQ hG e3 D4 E_p101 S_p101 X_p101
    (Or.inr (Or.inr s_p1011))
    (Or.inr s_p1010)
def E_p100 : ℕ := E_p10
def S_p100 : ℕ := S_p10
def X_p100 : List ℕ := cond (Nat.beq e2.fl 0) (e2.em :: X_p10) X_p10
def E_p1001 : ℕ := E_p100 &&& e3.ez
def S_p1001 : ℕ := S_p100 + e3.p
def X_p1001 : List ℕ := X_p100
set_option maxHeartbeats 0 in
-- 13526 nodes
theorem s_p1001 : SW D4 E_p1001 S_p1001 X_p1001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p1000 : ℕ := E_p100
def S_p1000 : ℕ := S_p100
def X_p1000 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p100) X_p100
def E_p10001 : ℕ := E_p1000 &&& e4.ez
def S_p10001 : ℕ := S_p1000 + e4.p
def X_p10001 : List ℕ := X_p1000
set_option maxHeartbeats 0 in
-- 12463 nodes
theorem s_p10001 : SW D5 E_p10001 S_p10001 X_p10001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p10000 : ℕ := E_p1000
def S_p10000 : ℕ := S_p1000
def X_p10000 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p1000) X_p1000
def E_p100001 : ℕ := E_p10000 &&& e5.ez
def S_p100001 : ℕ := S_p10000 + e5.p
def X_p100001 : List ℕ := X_p10000
set_option maxHeartbeats 0 in
-- 9492 nodes
theorem s_p100001 : SW D6 E_p100001 S_p100001 X_p100001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p100000 : ℕ := E_p10000
def S_p100000 : ℕ := S_p10000
def X_p100000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p10000) X_p10000
set_option maxHeartbeats 0 in
-- 18729 nodes
theorem s_p100000 : SW D6 E_p100000 S_p100000 X_p100000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p10000 : SW D5 E_p10000 S_p10000 X_p10000 :=
  nodeQ hG e5 D6 E_p10000 S_p10000 X_p10000
    (Or.inr (Or.inr s_p100001))
    (Or.inr s_p100000)
theorem s_p1000 : SW D4 E_p1000 S_p1000 X_p1000 :=
  nodeQ hG e4 D5 E_p1000 S_p1000 X_p1000
    (Or.inr (Or.inr s_p10001))
    (Or.inr s_p10000)
theorem s_p100 : SW D3 E_p100 S_p100 X_p100 :=
  nodeQ hG e3 D4 E_p100 S_p100 X_p100
    (Or.inr (Or.inr s_p1001))
    (Or.inr s_p1000)
theorem s_p10 : SW D2 E_p10 S_p10 X_p10 :=
  nodeQ hG e2 D3 E_p10 S_p10 X_p10
    (Or.inr (Or.inr s_p101))
    (Or.inr s_p100)
theorem s_p1 : SW D1 E_p1 S_p1 X_p1 :=
  nodeQ hG e1 D2 E_p1 S_p1 X_p1
    (Or.inr (Or.inr s_p11))
    (Or.inr s_p10)
def E_p0 : ℕ := E_proot
def S_p0 : ℕ := S_proot
def X_p0 : List ℕ := cond (Nat.beq e0.fl 0) (e0.em :: X_proot) X_proot
def E_p01 : ℕ := E_p0 &&& e1.ez
def S_p01 : ℕ := S_p0 + e1.p
def X_p01 : List ℕ := X_p0
def E_p011 : ℕ := E_p01 &&& e2.ez
def S_p011 : ℕ := S_p01 + e2.p
def X_p011 : List ℕ := X_p01
def E_p0111 : ℕ := E_p011 &&& e3.ez
def S_p0111 : ℕ := S_p011 + e3.p
def X_p0111 : List ℕ := X_p011
set_option maxHeartbeats 0 in
-- 4084 nodes
theorem s_p0111 : SW D4 E_p0111 S_p0111 X_p0111 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0110 : ℕ := E_p011
def S_p0110 : ℕ := S_p011
def X_p0110 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p011) X_p011
set_option maxHeartbeats 0 in
-- 17380 nodes
theorem s_p0110 : SW D4 E_p0110 S_p0110 X_p0110 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p011 : SW D3 E_p011 S_p011 X_p011 :=
  nodeQ hG e3 D4 E_p011 S_p011 X_p011
    (Or.inr (Or.inr s_p0111))
    (Or.inr s_p0110)
def E_p010 : ℕ := E_p01
def S_p010 : ℕ := S_p01
def X_p010 : List ℕ := cond (Nat.beq e2.fl 0) (e2.em :: X_p01) X_p01
def E_p0101 : ℕ := E_p010 &&& e3.ez
def S_p0101 : ℕ := S_p010 + e3.p
def X_p0101 : List ℕ := X_p010
set_option maxHeartbeats 0 in
-- 15168 nodes
theorem s_p0101 : SW D4 E_p0101 S_p0101 X_p0101 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0100 : ℕ := E_p010
def S_p0100 : ℕ := S_p010
def X_p0100 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p010) X_p010
def E_p01001 : ℕ := E_p0100 &&& e4.ez
def S_p01001 : ℕ := S_p0100 + e4.p
def X_p01001 : List ℕ := X_p0100
set_option maxHeartbeats 0 in
-- 8680 nodes
theorem s_p01001 : SW D5 E_p01001 S_p01001 X_p01001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p01000 : ℕ := E_p0100
def S_p01000 : ℕ := S_p0100
def X_p01000 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0100) X_p0100
def E_p010001 : ℕ := E_p01000 &&& e5.ez
def S_p010001 : ℕ := S_p01000 + e5.p
def X_p010001 : List ℕ := X_p01000
set_option maxHeartbeats 0 in
-- 7727 nodes
theorem s_p010001 : SW D6 E_p010001 S_p010001 X_p010001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p010000 : ℕ := E_p01000
def S_p010000 : ℕ := S_p01000
def X_p010000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p01000) X_p01000
set_option maxHeartbeats 0 in
-- 16182 nodes
theorem s_p010000 : SW D6 E_p010000 S_p010000 X_p010000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p01000 : SW D5 E_p01000 S_p01000 X_p01000 :=
  nodeQ hG e5 D6 E_p01000 S_p01000 X_p01000
    (Or.inr (Or.inr s_p010001))
    (Or.inr s_p010000)
theorem s_p0100 : SW D4 E_p0100 S_p0100 X_p0100 :=
  nodeQ hG e4 D5 E_p0100 S_p0100 X_p0100
    (Or.inr (Or.inr s_p01001))
    (Or.inr s_p01000)
theorem s_p010 : SW D3 E_p010 S_p010 X_p010 :=
  nodeQ hG e3 D4 E_p010 S_p010 X_p010
    (Or.inr (Or.inr s_p0101))
    (Or.inr s_p0100)
theorem s_p01 : SW D2 E_p01 S_p01 X_p01 :=
  nodeQ hG e2 D3 E_p01 S_p01 X_p01
    (Or.inr (Or.inr s_p011))
    (Or.inr s_p010)
def E_p00 : ℕ := E_p0
def S_p00 : ℕ := S_p0
def X_p00 : List ℕ := cond (Nat.beq e1.fl 0) (e1.em :: X_p0) X_p0
def E_p001 : ℕ := E_p00 &&& e2.ez
def S_p001 : ℕ := S_p00 + e2.p
def X_p001 : List ℕ := X_p00
def E_p0011 : ℕ := E_p001 &&& e3.ez
def S_p0011 : ℕ := S_p001 + e3.p
def X_p0011 : List ℕ := X_p001
set_option maxHeartbeats 0 in
-- 15091 nodes
theorem s_p0011 : SW D4 E_p0011 S_p0011 X_p0011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0010 : ℕ := E_p001
def S_p0010 : ℕ := S_p001
def X_p0010 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p001) X_p001
def E_p00101 : ℕ := E_p0010 &&& e4.ez
def S_p00101 : ℕ := S_p0010 + e4.p
def X_p00101 : List ℕ := X_p0010
set_option maxHeartbeats 0 in
-- 9880 nodes
theorem s_p00101 : SW D5 E_p00101 S_p00101 X_p00101 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p00100 : ℕ := E_p0010
def S_p00100 : ℕ := S_p0010
def X_p00100 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0010) X_p0010
def E_p001001 : ℕ := E_p00100 &&& e5.ez
def S_p001001 : ℕ := S_p00100 + e5.p
def X_p001001 : List ℕ := X_p00100
set_option maxHeartbeats 0 in
-- 6285 nodes
theorem s_p001001 : SW D6 E_p001001 S_p001001 X_p001001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p001000 : ℕ := E_p00100
def S_p001000 : ℕ := S_p00100
def X_p001000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p00100) X_p00100
set_option maxHeartbeats 0 in
-- 15473 nodes
theorem s_p001000 : SW D6 E_p001000 S_p001000 X_p001000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p00100 : SW D5 E_p00100 S_p00100 X_p00100 :=
  nodeQ hG e5 D6 E_p00100 S_p00100 X_p00100
    (Or.inr (Or.inr s_p001001))
    (Or.inr s_p001000)
theorem s_p0010 : SW D4 E_p0010 S_p0010 X_p0010 :=
  nodeQ hG e4 D5 E_p0010 S_p0010 X_p0010
    (Or.inr (Or.inr s_p00101))
    (Or.inr s_p00100)
theorem s_p001 : SW D3 E_p001 S_p001 X_p001 :=
  nodeQ hG e3 D4 E_p001 S_p001 X_p001
    (Or.inr (Or.inr s_p0011))
    (Or.inr s_p0010)
def E_p000 : ℕ := E_p00
def S_p000 : ℕ := S_p00
def X_p000 : List ℕ := cond (Nat.beq e2.fl 0) (e2.em :: X_p00) X_p00
def E_p0001 : ℕ := E_p000 &&& e3.ez
def S_p0001 : ℕ := S_p000 + e3.p
def X_p0001 : List ℕ := X_p000
def E_p00011 : ℕ := E_p0001 &&& e4.ez
def S_p00011 : ℕ := S_p0001 + e4.p
def X_p00011 : List ℕ := X_p0001
set_option maxHeartbeats 0 in
-- 7365 nodes
theorem s_p00011 : SW D5 E_p00011 S_p00011 X_p00011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p00010 : ℕ := E_p0001
def S_p00010 : ℕ := S_p0001
def X_p00010 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0001) X_p0001
set_option maxHeartbeats 0 in
-- 19069 nodes
theorem s_p00010 : SW D5 E_p00010 S_p00010 X_p00010 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p0001 : SW D4 E_p0001 S_p0001 X_p0001 :=
  nodeQ hG e4 D5 E_p0001 S_p0001 X_p0001
    (Or.inr (Or.inr s_p00011))
    (Or.inr s_p00010)
def E_p0000 : ℕ := E_p000
def S_p0000 : ℕ := S_p000
def X_p0000 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p000) X_p000
def E_p00001 : ℕ := E_p0000 &&& e4.ez
def S_p00001 : ℕ := S_p0000 + e4.p
def X_p00001 : List ℕ := X_p0000
def E_p000011 : ℕ := E_p00001 &&& e5.ez
def S_p000011 : ℕ := S_p00001 + e5.p
def X_p000011 : List ℕ := X_p00001
set_option maxHeartbeats 0 in
-- 8062 nodes
theorem s_p000011 : SW D6 E_p000011 S_p000011 X_p000011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p000010 : ℕ := E_p00001
def S_p000010 : ℕ := S_p00001
def X_p000010 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p00001) X_p00001
set_option maxHeartbeats 0 in
-- 16160 nodes
theorem s_p000010 : SW D6 E_p000010 S_p000010 X_p000010 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p00001 : SW D5 E_p00001 S_p00001 X_p00001 :=
  nodeQ hG e5 D6 E_p00001 S_p00001 X_p00001
    (Or.inr (Or.inr s_p000011))
    (Or.inr s_p000010)
def E_p00000 : ℕ := E_p0000
def S_p00000 : ℕ := S_p0000
def X_p00000 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0000) X_p0000
def E_p000001 : ℕ := E_p00000 &&& e5.ez
def S_p000001 : ℕ := S_p00000 + e5.p
def X_p000001 : List ℕ := X_p00000
set_option maxHeartbeats 0 in
-- 19353 nodes
theorem s_p000001 : SW D6 E_p000001 S_p000001 X_p000001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p000000 : ℕ := E_p00000
def S_p000000 : ℕ := S_p00000
def X_p000000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p00000) X_p00000
def E_p0000001 : ℕ := E_p000000 &&& e6.ez
def S_p0000001 : ℕ := S_p000000 + e6.p
def X_p0000001 : List ℕ := X_p000000
set_option maxHeartbeats 0 in
-- 13553 nodes
theorem s_p0000001 : SW D7 E_p0000001 S_p0000001 X_p0000001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0000000 : ℕ := E_p000000
def S_p0000000 : ℕ := S_p000000
def X_p0000000 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p000000) X_p000000
def E_p00000001 : ℕ := E_p0000000 &&& e7.ez
def S_p00000001 : ℕ := S_p0000000 + e7.p
def X_p00000001 : List ℕ := X_p0000000
set_option maxHeartbeats 0 in
-- 7889 nodes
theorem s_p00000001 : SW D8 E_p00000001 S_p00000001 X_p00000001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p00000000 : ℕ := E_p0000000
def S_p00000000 : ℕ := S_p0000000
def X_p00000000 : List ℕ := cond (Nat.beq e7.fl 0) (e7.em :: X_p0000000) X_p0000000
set_option maxHeartbeats 0 in
-- 13456 nodes
theorem s_p00000000 : SW D8 E_p00000000 S_p00000000 X_p00000000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p0000000 : SW D7 E_p0000000 S_p0000000 X_p0000000 :=
  nodeQ hG e7 D8 E_p0000000 S_p0000000 X_p0000000
    (Or.inr (Or.inr s_p00000001))
    (Or.inr s_p00000000)
theorem s_p000000 : SW D6 E_p000000 S_p000000 X_p000000 :=
  nodeQ hG e6 D7 E_p000000 S_p000000 X_p000000
    (Or.inr (Or.inr s_p0000001))
    (Or.inr s_p0000000)
theorem s_p00000 : SW D5 E_p00000 S_p00000 X_p00000 :=
  nodeQ hG e5 D6 E_p00000 S_p00000 X_p00000
    (Or.inr (Or.inr s_p000001))
    (Or.inr s_p000000)
theorem s_p0000 : SW D4 E_p0000 S_p0000 X_p0000 :=
  nodeQ hG e4 D5 E_p0000 S_p0000 X_p0000
    (Or.inr (Or.inr s_p00001))
    (Or.inr s_p00000)
theorem s_p000 : SW D3 E_p000 S_p000 X_p000 :=
  nodeQ hG e3 D4 E_p000 S_p000 X_p000
    (Or.inr (Or.inr s_p0001))
    (Or.inr s_p0000)
theorem s_p00 : SW D2 E_p00 S_p00 X_p00 :=
  nodeQ hG e2 D3 E_p00 S_p00 X_p00
    (Or.inr (Or.inr s_p001))
    (Or.inr s_p000)
theorem s_p0 : SW D1 E_p0 S_p0 X_p0 :=
  nodeQ hG e1 D2 E_p0 S_p0 X_p0
    (Or.inr (Or.inr s_p01))
    (Or.inr s_p00)
theorem s_proot : SW D0 E_proot S_proot X_proot :=
  nodeQ hG e0 D1 E_proot S_proot X_proot
    (Or.inr (Or.inr s_p1))
    (Or.inr s_p0)

/-- the window closure bound for all tables at once -/
theorem closure_le_q : ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) →
    load m Wq V ≤ QCAP → ∀ k < NK, load m (T k) V ≤ cap k := by
  intro V hV hF hq
  rw [← hQCAP] at hq
  exact rootQW D0 E0 Lout (by decide +kernel) hcov hLout hwf s_proot V hV hF hq

theorem closure_sum_q (k : ℕ) (hk : k < NK) (w : Fin 25 × Fin 30 → ℕ) (hw : ∀ e, w e ≤ T k e.1 e.2.val)
    (V : Finset (Fin 25)) (hV : closedA m A V) (hF : ∀ i ∈ F, i ∉ V) (hq : load m Wq V ≤ QCAP)
    (s : Finset (Fin 25 × Fin 30)) (hs : s ⊆ V ×ˢ colsF m V) : ∑ e ∈ s, w e ≤ cap k :=
  le_trans (sum_le_load m (T k) w hw V s hs) (closure_le_q V hV hF hq k hk)

/-- the window cells (Wq is 0/1): row masks -/
def qrow : List ℕ := [744974922,0,967428979,69798982,954440167,710265962,708030025,35989770,989820791,1005514479,866374390,862669301,922673115,644197923,937163631,728406902,788396797,803993083,802680791,801071023,519827390,535289725,466295539,238479459,459920327]
def qcells : Finset (Fin 25 × Fin 30) := Finset.univ.filter fun x => (qrow.getD x.1.val 0).testBit x.2.val
set_option maxRecDepth 100000 in
theorem hqbits : ∀ (i : Fin 25) (j : Fin 30), Wq i j.val ≤ if (qrow.getD i.val 0).testBit j.val then 1 else 0 := by
  decide +kernel

theorem hqcells : ∀ (i : Fin 25) (j : Fin 30), Wq i j.val ≤ if (i, j) ∈ qcells then 1 else 0 := by
  intro i j
  have h : (i, j) ∈ qcells ↔ (qrow.getD i.val 0).testBit j.val = true := by simp [qcells]
  have h1 := hqbits i j
  by_cases hb : (qrow.getD i.val 0).testBit j.val = true
  · rw [if_pos (h.2 hb)]; rw [if_pos hb] at h1; exact h1
  · rw [if_neg (fun hm => hb (h.1 hm))]; rw [if_neg hb] at h1; exact h1

/-- the window as a cell count -/
theorem closure_le_qc : ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) →
    (qcells ∩ V ×ˢ colsF m V).card ≤ QCAP → ∀ k < NK, load m (T k) V ≤ cap k :=
  fun V hV hF hq => closure_le_q V hV hF (le_trans (load_le_card m Wq qcells hqcells V) hq)

/-- hub form: V closed (all rows) and the rows of F not in V -/
theorem closed_out (V : Finset (Fin 25))
    (h : ∀ i : Fin 25, (∀ j ∈ colsF m V, (m.getD i.val 0).testBit j.val = false) → i ∈ V)
    (hF : ∀ i ∈ F, i ∉ V) : closedA m A V ∧ ∀ i ∈ F, i ∉ V :=
  ⟨fun i _ hi => h i hi, hF⟩

end Q0

#print axioms Q0.closure_le_q
#print axioms Q0.closure_le_qc
#print axioms Q0.closure_sum_q
#print axioms Q0.closed_out


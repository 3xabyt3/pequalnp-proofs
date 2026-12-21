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

namespace Q7
open AG25C AG25M AG25V AG25QW

def m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
set_option maxRecDepth 100000
def c : ℕ := 10
def NK : ℕ := 7
def d : ℕ := 20
def b : ℕ := 189
def P0 : ℕ := 0x1001248006a80033_200174000d70009e_c003800000000000_0000000000000000_0000000000000000_0000000000000004_0020a001cd000db8_0056000036001d30_00e2800000000020_01bb000af8008700_0370001c00012780_0420000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000020008_80007180004c0000_000036000000005f_4000000000100027_80006c00162000c5_0007b00000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_000000002000e100_04b8002b40020a00_0f90008800058800_00000001000b0800_5d40035c00029000_5180004000072000_0000000800600002_f6000810009d0005_f4002d2000560000_0000000000000000_0000000000000000_0000000000000000_000002001c0000ec_80038000218000bc_000590004c400000_0000100073000844_003600019d000c30_0051c0023c000000_0000000000000000_0000000000000000_0000000000000000_0004000ea0002f00_0b100059c0038000_0bc000e480000000_0000000000000000_0000000000000000_0000000000000000_010002e0000e4000_0000099000240002_a8001a0000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000002_000c20006e0004dc_002fc00073000f38_0057400000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000400_126000a20000c000_358002820008e000_8000000000000000_0000000000000000_0000000000000000_000000000001000c_d80043c000c8000e_d000ad8003f0001b_a000000000000000_0000000000000000_0000000000000000
def P1 : ℕ := 0
def P2 : ℕ := 0x10006800040c0010_6001de0005700028_80020c0000000000_8006a8003b4001ca_0009680051c001a6_001e400000000004_0005c00102000670_004740018c0004e0_004d800000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000800_430002520013f000_8700026800536000_a100000000004002_8e0011e0008b0007_6c0034c000950003_5800000000000000_0000000000000000_0000000000000000_0000000000100027_80019c0000000000_0000000000000238_0000000000000000_0000000000000000_0000000000000000_0000000004001e80_0090000a10002080_021c00155000e380_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000800000000_0000000000198003_4800000000000000_0000004000de0000_20003e000704001e_a001530001f00000_0000020014d000bb_0003c8000000003e_0006500000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_00040006c0000000_0000001500000000_0000003400000000_0000000000000000_0000000000000000_0000000000000000_01000590003ac002_f000238000fd0007_24003a6000000000_080041c0018c0015_a0000b00025c0020_a000f70000000000_0000000000000000_0000000000000000_0000000000000002_00177000840003fc_001920013f0002f0_006bc00000000010_00c38001ec003ca0_006e0006280074c0_0462000000000080_061c0056e0014b00_085800bb80031000_0d40000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000010006_f8003840004a0000_8000068000540000_0000000000080034_80018e0003a000e9_0002f0001d0000c0
def P3 : ℕ := 0x20_007a000650001980_01fc000db0007e00_04d8000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_00000000001000d7_8007f0002b2001bc_000ca00059c001f0_0000000000000000_0000000000000000_0000000000000000_0000000004001180_00f8000a78002080_0242000740007580_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000800a70004_0200236001290009_5c00186001910000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0004004ca0021b00_121800cd80040000_29c0013300000000_0020008300047000_2dc001c4000e1000_500003e400000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000002_0005d00030800338_0003000000000080_0024800000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000002001_1a0004d0005d4001_7e00122000ef8006_bc00000000010009_f80048c001c80018_6000948007b80020_a000000000000000_0000000000000000_0000000000000000
def P4 : ℕ := 0x1000c5800914002f_2001470013580069_4003240000000000_8005500040a00125_000ca0007f4003f4_0010500000000004_0009e000f3000348_0013800096000640_0018800000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000004003_38001310006a0005_6400328000ff0000_c800000000020021_8000c00001ac0025_6000a50008500054_4000000000100005_80020c0017800017_0001780016c000aa_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_000000010006a000_22000186000c7000_300000400012e000_0000000800010000_14000730000e0000_ec001ba000000000_0000004000f4000e_1000100003680010_4000890009880000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_00008002cc000e20_016d0004a8000080_0076000690000000_0004000000000700_0000001b00003800_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_08007f80020c0012_00007b800484003f_c001bc0000000000_4000da0002f0003d_8003400004a0000b_000e000000000002_001ba0009b0003bc_00376001ac000e60_006cc00000000010_008d0003dc005800_01f1000db00072c0_0528000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000002000_0000000000648003_06001f8000758004_1800000000010001_78003dc000980000_0000130000000000_000000000008005e_800280001aa000a0_80040c0022600092
def P5 : ℕ := 0x1000618002440000_0000db000918006b_4000000000000000_0000000000000000_0000000000000000_0000000000000004_0005c000a10004b0_00574001cc0010e0_00a6800000000000_0000000000000000_0000000000000000_0000000000000100_0ac8003780000000_1780009c00056c00_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000020015_2000718004cc0011_8001570005e00000_0000000000000000_0000000000000000_0000000000000000_00000000008003e8_00126000000005f8_008d800344001d10_0000000000000000_0000000000000000_0000000000000000_0000000020010400_076800a180009800_0cb000608005fc00_0000000000000000_0000000000000000_0000000000000000_0000000800438001_64000000005e8006_94000e6001080000_0000004003040014_f000e80003f00029_8001af0016280000_000002000fa000dc_800000001be0010b_00064000b4800000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0004003b80026400_07d8006b00035600_0410000000000000_002000e9000d9800_58800312000ad000_8800056400000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000002_0006d00022800724_0009800072000580_0000000000000010_00928003d0000000_00e1000328004400_0000000000000000_0000000000000000_0000000000000000_0000000000000400_0ce0006f000db000_54c00282000a7000_0000000000000000_0000000000000000_0000000000000000_000000000001000c_40003440037e0015_a000820003240021_6000000000000000_0000000000000000_0000000000000000
def P6 : ℕ := 0x1000d300062c0044_e000000000000000_0003460000000000_0000000000000000_0000000000000000_0000000000000004_0013600055000908_0056c001f80017a0_00a3000000000000_0000000000000000_0000000000000000_0000000000000100_03000021c0023e00_0000000000000000_25c0000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_000000000010008e_000320000da0010d_0005c8005fc00000_00000000008003e8_002bc00289001110_00000004aa000ab0_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_000000010003d000_5b00007a001a3001_020000000014a000_00000008004cc003_aa00125000c18000_0000312001970000_0000004001f40008_300078000000004c_c000000008080000_0000000000000000_0000000000000000_0000000000000000_00001000738006bc_001c800000000000_0000000294000000_0000000000000000_0000000000000000_0000000000000000_000400346001a100_0e40000000029200_1de0012380000000_0020014b000bd800_5a4002a2001bb001_3480061800000000_0100000000000000_a200000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000002_0005400000000344_0025400000000000_001fc00000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000400_3ae001be000bc000_7ec0037200204000_c580000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000080043_c001f6000e400000_0008880021600069
def P7 : ℕ := 0x100_0bc0005d00018800_0d9000a480055400_2420000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_000000000010006a_8000f00021400103_000cf8004a40010e_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000020011100_0af0005fc001dc00_040000680003e000_0000000000000000_0000000000000000_0000000000000000_0000000800674003_7c001d8000a20006_e40032a002230000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_00001000e60006bc_001c200244000d20_0061c00120000000_0000000000000000_0000000000000000_0000000000000000_0004000960007800_0e18008a4003c000_153000b300000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_080057c002560010_9000bd80068c002b_4000a20000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000400_4fa0018e000d4800_8640028800231000_c680000000000000_0000000000000000_0000000000000000_000000000001000a_1000624003160015_7000838005340044_c000000000000000_0000000000000000_0000000000000000
def P8 : ℕ := 0x1000000000000000_00011d0000000064_c003120000000000_8002d800210000c4_0001700004c00000_0000000000000004_000c8000a60005b8_001b80015e000a00_0000000000000000_0000000000000000_0000000000000000_0000000000000100_0000000000000000_0330000000008400_1c60000000000000_0000000000000000_0000000000000000_0000000000004000_0000000000000001_e400000000700000_0000000000020000_000000000328001c_20013c0000a0006c_0000000000100000_0000000009200000_0003d8000000006a_00000000008008a4_0034200000000d08_00000001c2001210_0000000004002600_01330011f8001400_0214000870005280_000000002000e100_0908008940016c00_1960002e00029c00_0000000100000000_0000048a000f6001_3380053000264000_00000008002c0001_6a00000000050000_000009a000000000_0000000000000000_0000000000000000_0000000000000000_0000020000000000_0000000026e0019d_000a680000000000_00001000ed800000_0020400128000000_005fc002a2000000_00008008e8003740_00000005480068c0_0100000050000000_0000000000000000_0000000000000000_0000000000000000_002001b7000be800_30000092000eb000_6080013000000000_010007b8004c4001_8600111000000007_30000ec000000000_080000000334000a_3000000004b40005_2000780000000000_0000000000000000_0000000000000000_0000000000000002_0000000000000000_000b400000000000_0000000000000010_001d00051c000000_00e50004780004c0_0000000000000080_07b00014e0019100_09d000798000b400_1570000000000000_0000000000000000_0000000000000000_0000000000002001_7b000e1000000001_7e00000000478005_7800000000010000_00000000010e0008_f000558000000000_0000000000080000_000000000e90000c_0000000015200000
def P9 : ℕ := 0x1000c00000000014_4000000003700000_0000000000000000_800548003640016f_000fa0003400034a_0014f00000000004_00000000b40004e0_0000000036001360_001e800000000000_0000000000000000_0000000000000000_0000000000000100_04e000000001ac00_0000004680000000_0000000000000800_0cc0041200158000_e98002c400000001_7500000000004003_2e00000000510000_0000174001c10001_f800000000020016_5000000004a80045_4000f9000d080000_0000000000100000_0000f800062000db_0002a8002f800154_0000000000000000_0000000000000000_0000000000000000_0000000004000000_0087000000006bc0_007c000d50000000_0000000020001b00_0a3800000000fe00_0040005300069400_00000001000a1800_0000015a001fd000_6380000000336000_0000000000000000_0000000000000000_0000000000000000_0000004000000012_0000000000000000_000000000af00000_000002001f900000_0007600038a0024b_000a580073000000_0000100000000000_0000000000000238_0000000228000000_0000000000000000_0000000000000000_0000000000000000_0004000000000000_0000000000002e00_0cc0000000000000_0020016b00087800_5800036400000000_5580053c00000000_01000a1800a28001_2400000000a98000_0000108000000000_0000000000000000_0000000000000000_0000000000000000_40006c0013b00095_0003f8001a400161_000a600000000002_0000000000000000_0000000000000000_0000000000000010_00000004d4000a80_0070000428003380_0000000000000000_0000000000000000_0000000000000000_0000000000000400_10a000a200081000_2580011400183000_0000000000002000_76000bf8003c4000_0000102000000000_0000000000010000_d800000000000000_000053800518000c_6000000000080057_000000001ab00000_0000f0000b400105
def P10 : ℕ := 0x1000280003780000_00012f0000000000_0002460000000000_80045c002a8001b9_000ac00061c00418_0015400000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000100_0000000600000000_0df0000000000000_0000000000000800_6700039a001a3000_fb00074000000001_6200000000004001_34000db000000000_0000000000ba0002_2000000000000000_0000000000000000_0000000000000000_0000000000100071_0000f00027400000_000000001a000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000100034800_26c002f80006c000_b5000000000a4000_000000080021c000_cc000000000d0000_00001a8000280000_00000040025a0013_0000ac80085c0046_6000000008680000_000002000000001b_8000000016800135_0005a00000000000_0000000000000000_0000000000000000_0000000000000000_0000800488004180_0000000ae800afc0_04aa002140000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0100000000078002_c00016d000000000_0000324000000000_0000000000000000_0000000000000000_0000000000000000_4003b2001540012f_00092c003e800206_0010480000000002_001140009a8003e8_001ce00000000000_0020000000000010_00c9800648000000_013e000998008840_0276000000000080_048c004260019f00_095000a78002ac00_1ec0000000000000_0000000000000000_0000000000000000_0000000000002001_f300078800000002_6c00000000000006_7400000000010006_480048c003300006_70002c0006cc0016_e000000000000000_0000000000000000_0000000000000000
def P11 : ℕ := 0x1000510002e00008_8000d10006d8002f_c000000000000000_80032400122000bc_000d18006e00030a_001a100000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000100_0000002800005c00_0000000800000000_0000000000000800_8f400428001cf000_b6000798005c0002_8a00000000000000_0000000000000000_0000000000000000_0000000000020021_c001388005080006_4000e3000ac00000_000000000010000e_800270000ce000b3_000370002a0001a4_0000000000000000_0000000000000000_0000000000000000_0000000004001160_00980004c80038c0_0252001190000000_0000000000000000_0000000000000000_0000000000000000_000000010008c800_6700000000043000_47800734002ba000_0000000800000000_0000000000000000_0000000000630000_0000000000000000_0000000000000000_0000000000000000_0000020015100044_0002c80006200040_0003a00058000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0004000000000500_04f0001300000000_07b0000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_08008500022e0016_f000ea00046c001e_6002090000000000_4001920003d00080_000270002b0000a0_0010680000000002_000e3000f5800178_00000000cc000bd8_0000000000000010_00b1800668002800_015c0009100056c0_0000000000000080_03580027a0026800_17d000840003ea00_26f0000000000000_0000000000000000_0000000000000000_0000000000002001_d30006c0007b8002_9e0016d000e30000_0000000000000000_0000000000000000_0000000000000000_000000000008004e_c002240009a00096_8004f4000000003f
def P12 : ℕ := 0x1000000002a40013_60001b0000000006_c000320000000000_8006700015e00138_000ab0005500034a_0014a00000000000_0000000000000000_0000000000000000_0000000000000020_016f0001b8003b40_0146001830009600_03e0000000000100_0000001640000000_0000000e00000000_0000000000000000_0000000000000000_0000000000000000_0000000000004000_00000420003a8000_58000ac000000006_d000000000020000_00003c0002dc0000_0000a60000000000_0000000000100043_8000500019e00052_0001a0005bc0001c_0000000000800804_00000001cf0004c0_0083800306000f10_0000000004001820_0110000000004900_00820004e0002780_000000002000da00_05800007c0014a00_1230006600017800_0000000100000000_51c0006c0008c000_0e00052400182000_0000000000000000_0000000000000000_0000000000000000_000000400000000b_30001b0002ec0002_e0003f0000000000_000002000000002f_8002380000000000_0003780003800000_0000000000000000_0000000000000000_0000000000000000_000080089c0020a0_018e000c88003cc0_027c001930000000_0004000000000000_05a0002800000000_0000003000000000_0020012100000000_4640009400096000_750000b000000000_0100067800000000_0000000000140000_000007c000000000_0800000000d60009_8000398000000002_e0005c0000000000_4002460011f00048_0003100024000046_0001f80000000002_0000000000000000_0000000000000000_0015800000000000_0000000000000000_0000000000000000_0000000000000080_0cb80041e0010d00_09f000400002c200_1350000000000400_0dc0000000009000_14c00000000ce000_aa80000000000000_0000000000000000_0000000000000000_0000000000010000_00002b8000d60005_c000000000000018_6000000000080000_0001b0000d000060_000258001a2000d2
def P13 : ℕ := 0x10008e800404002f_400000000d680074_0003120000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000020_00b00008e0005400_0314000d20007580_04b0000000000100_0a60003b8002ee00_000000e20008ac00_3e20000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000020008_80004c800080003d_0000950006180043_4000000000100082_0002f8000000010c_0001d80006400102_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_000000002001a200_068800560004f600_188000a18005d000_0000000000000000_0000000000000000_0000000000000000_00000008005c0002_fc0010c000948004_28001a8000360000_0000004002f0000e_9000b7000000002a_0001b70006d00000_0000000000000000_0000000000000000_0000000000000000_0000100051800708_0029c00000000d80_0059400188000000_0000000000000000_0000000000000000_0000000000000000_0004002180017300_0558000000018200_1130012100000000_0020001200089000_568001b800108000_c30003bc00000000_010004a800184001_ba00000000780004_8c0003e000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000010_004c0000f8002080_017b000470000140_026a000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000010004_480019c0019c0004_f000348000200006_8000000000080068_800350000f600000_00060c0028600000
def P14 : ℕ := 0x1000000000000000_0000000000000000_0000000000000000_8001e0002ba0016d_0009b000514001f0_0014100000000000_0000000000000000_0000000000000000_0000000000000020_01b4000ca00055c0_0268000d50002f00_0364000000000100_0000000000000000_0000000000000000_0000000000000800_2f80037400101001_2a00048400000002_0d00000000004000_0000000000000000_0000000001c00007_6800000000020000_000000000350002c_e000130004300000_0000000000000000_0000000000000000_0000000000000000_00000000008005e8_0014a00000000ed8_00000001a6001320_0000000004003260_012e0012000056c0_03dc001c00000000_0000000000000000_0000000000000000_0000000000000000_0000000100000000_000003a600125000_bf00000000262000_0000000800380001_9000000000860000_000017a001120000_0000004003ee0019_00008f0000000028_600000000ca00000_0000020000000000_0000000024600214_000a600041000000_0000100111800000_0031400000000000_0000000348000000_0000800490001260_0000000300008600_02c0000a40000000_0004000000003500_00a8000000000000_1440000000000000_0000000000000000_0000000000000000_0000000000000000_01000da80068c002_a600000000000000_00002ee000000000_08000000034a0007_a0007b000468002d_a000360000000000_0000000000000000_0000000000000000_0000000000000002_0000000000000050_0008800000000000_0000000000000010_003d800430000000_003d000638000000_0000000000000000_0000000000000000_0000000000000000_0000000000000400_2040010200090000_41c00090000b5000_0000000000002000_6500086800000000_0000000000000000_0000000000010000_00000000018c0006_c000138003940000_0000000000080000_000000000ff00000_0008f8002cc0010c
def P15 : ℕ := 0x1000d1800680002e_2001870010280000_0000000000000000_0000000000000000_0000000000000000_0000000000000004_002ae0005c000458_000c000000001230_0088000000000000_0000000000000000_0000000000000000_0000000000000100_0000000000000000_0000000000000000_0000000000000800_69c00242001b3001_0980068000000002_5700000000000000_0000000000000000_0000000000000000_000000000002000d_90007c0005cc001b_6000e30011800000_000000000010006e_8002d40002000000_000410001b800000_0000000000000000_0000000000000000_0000000000000000_00000000040024c0_00d10004e8007300_0218001d50000000_0000000000000000_0000000000000000_0000000000000000_00000001000a8000_2c4000aa000eb000_cc00000000276000_0000000000000000_0000000000000000_0000000000000000_0000004001460009_80005e00068c0037_6000000016680000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_00008001d4003360_01ac0006f0002cc0_0452001c80000000_0004000000004300_0000000000000000_0450000000000000_0000000000000000_0000000000000000_0000000000000000_01000f580078c004_860028a0011e0000_00002ba000000000_08005ac001e20009_30008b00042c002c_a001940000000000_0000000000000000_0000000000000000_0000000000000002_0003b00045800000_000520018d000000_0000000000000010_00b08001c80045a0_00f00007280086c0_0000000000000080_01cc001880019600_07880024c0031200_1770000000000000_0000000000000000_0000000000000000_0000000000002001_31000b40005a4003_d6000fe000000000_0000000000010009_c000540000000002_6000000005a8000d_2000000000000000_0000000000000000_0000000000000000
def P16 : ℕ := 0x1000810006640000_000000000000006e_0000000000000000_0000000000000000_0000000000000000_0000000000000004_00260000700003d8_00124002c4000020_0064800000000020_0073000118006640_0178000680005780_01f4000000000100_00c8001e00000000_0000000000004400_0000000000000000_0000000000000000_0000000000000000_0000000000004000_34000d0000000000_0000000000260000_0000000000020010_10008d8001e4003d_6001640001980000_0000000000100022_80004800160000b8_0005b8000000010e_0000000000800550_0021200000001598_000000031c002390_00000000040013c0_0059000bb8003cc0_01cc000df0000000_000000002000ea00_022000b480033e00_0e1000558005a400_0000000000000000_0000000000000000_0000000000000000_0000000800000000_0000000000738000_0000000000240000_0000004000c40007_10004e8000000023_00015b0009c00000_000002000a80006e_0000000031000131_0005f8007c800000_000010006a00067c_0024e00000000000_0043400374000000_000080030c0017c0_0000000a70007e40_00e20019e0000000_0004000560000000_0000000000001c00_0000000000000000_0000000000000000_0000000000000000_0000000000000000_01000468000a0002_f200000000000002_e400262000000000_0000000000000000_0000000000000000_0000000000000000_4001ce0003b000ce_800444001c6000ba_000d280000000002_0009500027000178_0011c00000000000_0000000000000010_005f800410000000_00f60006b8000300_0000000000000080_0340000580009a00_00b8004dc0004c00_0430000000000400_2a60012c00148800_6d00018e00154000_0000000000002000_a600051800000000_0000000000970000_0000000000000000_0000000000000000_0000000000000000_0000000000080032_4002e8001b200000_000598002920018e
def P17 : ℕ := 0x100000000000003a_a0016e0006880041_8003440000000000_0000000000000000_0000000000000000_0000000000000004_00208001e0000238_0036000148000720_002c800000000020_0107000238001180_01de000cf0001f80_0280000000000100_0000000000013e00_0960000a00000000_03e0000000000800_2980023800008000_030000000021c000_2200000000004000_00000000004d8004_8c00192000540007_8000000000020000_0000000000f40016_2000160000000052_8000000000100008_000000000a000012_0001f800084000a4_0000000000000000_0000000000000000_0000000000000000_0000000004004d00_01d20005b80035c0_028000077000af80_0000000000000000_0000000000000000_0000000000000000_0000000100000000_000000de00066000_060003a4000b8000_00000008001dc000_16000b6000048000_000013e000000000_0000004002300017_5000430003080005_6001110005b80000_0000020000000000_0006f4000d400000_0005680061400000_0000100089800000_000680018e000648_001900017c000000_0000800600001aa0_00f7000c08003180_0164000d40000000_0000000000000000_0000000000000000_0000000000000000_00200206000b9000_2280019800174000_6a00023800000000_0000000000000000_0000000000000000_0000000000000000_0800000003bc0005_c000410002d4000a_e000030000000000_40025e001bb00012_800088001d40017b_0001480000000002_0000000000000000_0002c000000004c0_000b800000000010_00a6000974001ec0_008d0007900004c0_02d0000000000080_06580008c0000000_06b0001200020600_1620000000000400_15e0006a00000000_0000015a00009000_8c80000000000000_0000000000000000_0000000000000000_0000000000010000_0000000000000000_00001c800000000e_0000000000080000_00000000070000a1_8000840026e00114
def P18 : ℕ := 0x1000000000000012_e000000000000000_0000c40000000000_0000000000000000_0000000000000000_0000000000000004_00226000ff0002f8_000780019a0002d0_002f800000000020_01b0000ea0001300_0292001630002700_08e8000000000100_0000000000000000_0000000000000000_0000000000000800_47c001820004c000_7280058400000000_9400000000004000_0000000000b28000_00000000012d0007_9800000000020000_0000000005c40044_c0016c000b300036_8000000000000000_0000000000000000_0000000000000000_0000000000800810_0036a002e5001248_00000005600012b0_0000000000000000_0000000000000000_0000000000000000_0000000020017400_05280027c0021000_12d0006a00027400_0000000100000000_000000000011a000_7e00000000000000_00000008003d0001_620008c000560000_0000044000000000_0000004002a00012_20000a000000002c_8000000002500000_0000020000000000_000520001680022b_000b380021c00000_00001000b8800000_0015400000000000_00000001de000000_0000000000000000_0000000000000000_0000000000000000_0004000000000000_0000000000000000_0a90000000000000_00200269000fd000_27c0041e00139000_ac8007e800000000_01000a400057c002_aa00000000000000_000014a000000000_0800000001e60002_c0005c0002780016_8000830000000000_40023e0019f00000_00061c0020600114_0004f00000000002_000000000000009c_0013000000000000_0007400000000000_0000000000000000_0000000000000000_0000000000000080_059c002d60000c00_0578001f00025800_0980000000000000_0000000000000000_0000000000000000_0000000000002000_27000cf00038c000_0000000000000000_a000000000010000_00000000018a0009_3000048005e0001a_c000000000080000_0000000009700000_0007a0002220016f
def P19 : ℕ := 0x1000d100024c0000_0000e30009700046_8003900000000000_0000000000000000_0000000000000000_0000000000000004_0000000000000000_0000000000000430_0020800000000020_011d000a18004040_00ee00014000a800_0018000000000100_0078000000000000_0030000000000000_0000000000000800_024001b600128000_41000000002ca001_0a00000000004002_9000104000000005_b40026c000430007_6000000000000000_0000000000000000_0000000000000000_0000000000100006_8000a40001000020_000000000a800000_000000000080042c_002ac00000000088_009ac0014c000f10_00000000040004a0_0080000c08000c40_01400007a000b700_000000002000d600_0d700099c002ca00_1560011f8003ac00_0000000100012800_060001360008e000_00000634000ba000_0000000800000000_0000000000000003_9400000000370000_0000000000000000_0000000000000000_0000000000000000_000002000ce00056_000000000d2000b3_0001080000000000_0000000000000000_0000000000000000_0000000000000000_0000800464001280_0000000100004080_00d20009a0000000_0004000000000000_02e8000000000000_0000000000000000_0020010c0006e800_608001200010f000_6700038800000000_010002e8003cc003_1600057000d98002_d400118000000000_08004e4000ca001f_40008d80033c0009_8000df0000000000_4001820018a00094_8003440018c000d3_0003a00000000000_0000000000000000_0000000000000000_0000000000000010_000c000000000000_00540005d8003040_01a8000000000000_0000000000000000_0000000000000000_0000000000000400_2460016a000ed000_1d00018c000e6000_6400000000002000_0500000000000001_4c0009d0006c8004_2400000000010000_0000000001180001_5000028002800000_c000000000080040_c0016a0001d0007b_0001a00000000046
def P20 : ℕ := 0x8003a80024000128_0008b800014000ca_000c700000000004_00000000180007b8_001bc00000000730_004b800000000020_009b000958000380_031c001510009400_04e4000000000100_0000000940000000_0000000000000800_0000000000000000_0000000000000000_0000000000000000_0000000000004003_d8000af000668006_78002520011f000b_7800000000020008_e0005f0001cc000b_a000ce0001f00025_400000000010005e_0004f80005c00000_0000000004c000d4_00000000008004d0_00366001890004d0_0078c00172000b10_00000000040014c0_00720007800024c0_0094001430005400_0000000000000000_0000000000000000_0000000000000000_000000010003d800_0f80000000050000_15800430000f8000_0000000800000000_0000098000000000_0000094000130000_0000004000000000_00000000018c0007_c001150000680000_000002000000000c_00012c0000000002_0004a80000000000_00001000470003f0_0000000160000da0_007a80011e000000_0000000000000000_0000000000000000_0000000000000000_0004000d60001600_000000000000ba00_0000000000000000_0020005d00068800_11c000a200099000_4280013400000000_01000040001e0000_5000176000730003_6000216000000000_0800220000000007_2000588002d8001d_40003a0000000000_40026e0005b0005a_800160000d6000b1_0001d80000000000_0000000000000000_0000000000000000_0000000000000010_0014800190000fa0_00c0000000000000_0234000000000080_0178000000000500_0190000000002a00_0000000000000400_0c4001d6000c1000_50000230000ef000_d280000000002000_8d0005100075c001_ea0014b0007b0004_2c00000000010003_1000000000000000_00003a8000000000_0000000000000000_0000000000000000_0000000000000000
def P21 : ℕ := 0x8000000000000051_000000003680006c_0001d00000000004_001d000159000048_00504002160011a0_0080000000000020_00bc0004b0000800_00000012f0005180_0000000000000100_03c0001a80000000_0020001680029c00_0000000000000800_10c000600011a000_290004600026a001_1000000000004002_4a0009d000d30002_d40022c00116000b_7800000000020005_b000000000000001_e001340001c80044_0000000000100000_0003f00010000014_0008580000800158_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000020005c00_08e000000003c600_06a000298004e800_0000000100073000_3f40010e00156000_0000039800000000_0000000800000000_000008e000218000_3400000000000000_0000004001ba0010_7000b300067c0000_0000f90005f00000_000002000b900064_00048400380000cd_0005180032800000_0000000000000000_0000000000000000_0000000000000000_00008005d8002f20_015f000770004380_02940016a0000000_0004000000008500_01e0000000000000_0000003c00000000_0020000000022800_0000002e00000000_0000027c00000000_010005c8001e8002_800011f000700007_30000da000000000_08006e0002640015_900072000558000e_2000510000000000_0000000000000000_0000000000000000_0000000000000002_0004500000000000_0000000000000150_0000000000000010_001a8001c4000ac0_00a30003f00029c0_0202000000000080_04880020e0013b00_0a38002cc000c200_08b0000000000400_260000d100000000_2340018200000000_7c80000000002000_580005c0003c4001_5e00155000858005_7000000000000000_0000000000000000_0000000000000000_0000000000080007_c0016a0006800043_0000000000000162
def P22 : ℕ := 0x8008140034e0016d_000bc80067400234_0017100000000004_001ea001a3000ba0_005680042a001560_00d3000000000000_0000000000000000_0000000000000000_0000000000000100_0000000080002a00_0a70000000014000_0be0000000000800_82c004be0025e001_3400057000286001_eb00000000004000_36000cf0009b0004_2000180000670006_e000000000020011_50014a0005740012_c00166000d300064_c000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000004002100_00db0001b8002040_0166000e70009580_0000000000000000_0000000000000000_0000000000000000_0000000100091800_50c0032e00021000_d50003e800084000_0000000800238000_86001230002f8005_2c001f0000dc0000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000800540002240_01e6000958004d80_0238001350000000_0004001760000c00_0268001140001400_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0100072000344000_00000ea000af8005_28000a4000000000_0000000000000000_0000000000000000_0000000000000000_4003ba00083000a0_0004e80023a00234_0010680000000002_0004b0002a800000_00056000a0000698_0043000000000010_00758002f8001e20_00c60005d0003bc0_039c000000000080_02940020e0014d00_0dc0005080024400_11e0000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000010000_0000024000000008_5000118000000006_6000000000080048_80022e0000c00078_0003580013200000
def P23 : ℕ := 0x4_004380028b001298_009a800570001cb0_0105800000000020_00a20003a8004f00_0178001630005e00_05cc000000000100_0a70004ac0031200_1520003400049400_2ea0000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000100063_0001f4001520004b_0003d8002d800204_000000000080046c_002da001f40008b8_00674002c60019f0_0000000000000000_0000000000000000_0000000000000000_000000002000c500_046000310000d800_13a000d00000a800_000000010011f000_8180025400098000_6c000530003a4000_0000000000000000_0000000000000000_0000000000000000_0000004001ea000a_f0008e000648000a_c001080002380000_0000020017b0006f_0004780018000048_0004e80016c00000_0000100066000794_002b600294000ea0_00978001d2000000_0000000000000000_0000000000000000_0000000000000000_000400286001e700_0b1000a080038a00_15e000c600000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000002_0000000021800068_000f0000000002f0_0018400000000010_00580003a8002980_00be0008e8001280_00da000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_000000000001000a_c0004d00017c000d_f0006800021c0022_e00000000008008a_40015a0013100061_8001c000244000f6
def P24 : ℕ := 0x800900002ca0025a_000dc0004480027a_0016b00000000004_0027e000920006e8_0064c002cc0000e0_0032000000000000_0000000000000000_0000000000000000_0000000000000100_01c0000f80006a00_053000068000a400_0000000000000800_4000024600178000_64000490002d8001_6b00000000000000_0000000000000000_0000000000000000_0000000000020013_30008a800564000b_20006c000900005c_c000000000100095_0003880008c00056_000ac00025400296_0000000000000000_0000000000000000_0000000000000000_0000000004001960_00d20005680054c0_02d200167000c380_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000800000000_0000070000168002_a800000000970000_0000004003220018_90000d8004ac0022_a0015c0007600000_0000020007d00092_0002c00000000007_0000000000000000_0000000000000000_0000000000000000_0000000000000000_00008001f0003040_0203000a98004800_0260000b30000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0100098800144001_04000970006a8003_6800262000000000_08004b4001b20015_1000de0004c0002b_6001d40000000000_400318000e80005b_0006580021c0015b_000af80000000002_0011f000d7000364_000600019b000980_000f800000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000000000_0000000000002000_ba00040800530003_860016c001298003_7c00000000010004_6800170000b4000b_700061800340001c_c000000000080022_c002f80018600135_8004940029000199
def PR : List ℕ := [P0,P1,P2,P3,P4,P5,P6,P7,P8,P9,P10,P11,P12,P13,P14,P15,P16,P17,P18,P19,P20,P21,P22,P23,P24]
/-- table k (k < NK); table NK is the window table `Wq` -/
abbrev T : ℕ → Fin 25 → ℕ → ℕ := TV PR c (NK + 1)
/-- the window table -/
abbrev Wq : Fin 25 → ℕ → ℕ := T NK
def capL : List ℕ := [10000,10000,10000,10000,10000,10000,10000,50]
/-- cap of table k; `cap NK = QCAP` -/
def cap (k : ℕ) : ℕ := capL.getD k 0
def QCAP : ℕ := 50
theorem hQCAP : cap NK = QCAP := by decide +kernel
def A : Finset (Fin 25) := Finset.univ
def F : Finset (Fin 25) := {1}
def Lout : List (Fin 25) := [1]
def KM : ℕ := 0x1fffffffffffffff_ffffffffffffffff_ffffffffffffffff
def C : ℕ := 0x7ffe6bf63b_dfb1defd8ef7ec77_bf63bdfb1defd8ef
def H : ℕ := 0x8000040000_2000010000080000_4000020000100000
def HM : ℕ := 0x40000_2000010000080000_4000020000100000
def HQ : ℕ := 0x8000000000_0000000000000000_0000000000000000
def G : ℕ := guardR c (c + 11) (NK + 1 + 1)
def E0 : ℕ := EX b (fun _ => True)
def R23 : ℕ := P3
def R22 : ℕ := P7 + R23
def R21 : ℕ := P20 + R22
def R20 : ℕ := P12 + R21
def R19 : ℕ := P13 + R20
def R18 : ℕ := P17 + R19
def R17 : ℕ := P19 + R18
def R16 : ℕ := P6 + R17
def R15 : ℕ := P5 + R16
def R14 : ℕ := P21 + R15
def R13 : ℕ := P8 + R14
def R12 : ℕ := P0 + R13
def R11 : ℕ := P9 + R12
def R10 : ℕ := P14 + R11
def R9 : ℕ := P16 + R10
def R8 : ℕ := P2 + R9
def R7 : ℕ := P18 + R8
def R6 : ℕ := P4 + R7
def R5 : ℕ := P15 + R6
def R4 : ℕ := P10 + R5
def R3 : ℕ := P23 + R4
def R2 : ℕ := P11 + R3
def R1 : ℕ := P22 + R2
def R0 : ℕ := P24 + R1
def e0 : Ent := ⟨24, 0, EX b (fun j => okN m 24 j), EX b (fun j => ¬ okN m 24 j), P24, R0⟩
def e1 : Ent := ⟨22, 0, EX b (fun j => okN m 22 j), EX b (fun j => ¬ okN m 22 j), P22, R1⟩
def e2 : Ent := ⟨11, 0, EX b (fun j => okN m 11 j), EX b (fun j => ¬ okN m 11 j), P11, R2⟩
def e3 : Ent := ⟨23, 0, EX b (fun j => okN m 23 j), EX b (fun j => ¬ okN m 23 j), P23, R3⟩
def e4 : Ent := ⟨10, 0, EX b (fun j => okN m 10 j), EX b (fun j => ¬ okN m 10 j), P10, R4⟩
def e5 : Ent := ⟨15, 0, EX b (fun j => okN m 15 j), EX b (fun j => ¬ okN m 15 j), P15, R5⟩
def e6 : Ent := ⟨4, 0, EX b (fun j => okN m 4 j), EX b (fun j => ¬ okN m 4 j), P4, R6⟩
def e7 : Ent := ⟨18, 0, EX b (fun j => okN m 18 j), EX b (fun j => ¬ okN m 18 j), P18, R7⟩
def e8 : Ent := ⟨2, 0, EX b (fun j => okN m 2 j), EX b (fun j => ¬ okN m 2 j), P2, R8⟩
def e9 : Ent := ⟨16, 0, EX b (fun j => okN m 16 j), EX b (fun j => ¬ okN m 16 j), P16, R9⟩
def e10 : Ent := ⟨14, 0, EX b (fun j => okN m 14 j), EX b (fun j => ¬ okN m 14 j), P14, R10⟩
def e11 : Ent := ⟨9, 0, EX b (fun j => okN m 9 j), EX b (fun j => ¬ okN m 9 j), P9, R11⟩
def e12 : Ent := ⟨0, 0, EX b (fun j => okN m 0 j), EX b (fun j => ¬ okN m 0 j), P0, R12⟩
def e13 : Ent := ⟨8, 0, EX b (fun j => okN m 8 j), EX b (fun j => ¬ okN m 8 j), P8, R13⟩
def e14 : Ent := ⟨21, 0, EX b (fun j => okN m 21 j), EX b (fun j => ¬ okN m 21 j), P21, R14⟩
def e15 : Ent := ⟨5, 0, EX b (fun j => okN m 5 j), EX b (fun j => ¬ okN m 5 j), P5, R15⟩
def e16 : Ent := ⟨6, 0, EX b (fun j => okN m 6 j), EX b (fun j => ¬ okN m 6 j), P6, R16⟩
def e17 : Ent := ⟨19, 0, EX b (fun j => okN m 19 j), EX b (fun j => ¬ okN m 19 j), P19, R17⟩
def e18 : Ent := ⟨17, 0, EX b (fun j => okN m 17 j), EX b (fun j => ¬ okN m 17 j), P17, R18⟩
def e19 : Ent := ⟨13, 0, EX b (fun j => okN m 13 j), EX b (fun j => ¬ okN m 13 j), P13, R19⟩
def e20 : Ent := ⟨12, 0, EX b (fun j => okN m 12 j), EX b (fun j => ¬ okN m 12 j), P12, R20⟩
def e21 : Ent := ⟨20, 0, EX b (fun j => okN m 20 j), EX b (fun j => ¬ okN m 20 j), P20, R21⟩
def e22 : Ent := ⟨7, 0, EX b (fun j => okN m 7 j), EX b (fun j => ¬ okN m 7 j), P7, R22⟩
def e23 : Ent := ⟨3, 0, EX b (fun j => okN m 3 j), EX b (fun j => ¬ okN m 3 j), P3, R23⟩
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
-- 10080 nodes
theorem s_p111 : SW D3 E_p111 S_p111 X_p111 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p110 : ℕ := E_p11
def S_p110 : ℕ := S_p11
def X_p110 : List ℕ := cond (Nat.beq e2.fl 0) (e2.em :: X_p11) X_p11
def E_p1101 : ℕ := E_p110 &&& e3.ez
def S_p1101 : ℕ := S_p110 + e3.p
def X_p1101 : List ℕ := X_p110
set_option maxHeartbeats 0 in
-- 5567 nodes
theorem s_p1101 : SW D4 E_p1101 S_p1101 X_p1101 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p1100 : ℕ := E_p110
def S_p1100 : ℕ := S_p110
def X_p1100 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p110) X_p110
def E_p11001 : ℕ := E_p1100 &&& e4.ez
def S_p11001 : ℕ := S_p1100 + e4.p
def X_p11001 : List ℕ := X_p1100
set_option maxHeartbeats 0 in
-- 6056 nodes
theorem s_p11001 : SW D5 E_p11001 S_p11001 X_p11001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p11000 : ℕ := E_p1100
def S_p11000 : ℕ := S_p1100
def X_p11000 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p1100) X_p1100
set_option maxHeartbeats 0 in
-- 14733 nodes
theorem s_p11000 : SW D5 E_p11000 S_p11000 X_p11000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p1100 : SW D4 E_p1100 S_p1100 X_p1100 :=
  nodeQ hG e4 D5 E_p1100 S_p1100 X_p1100
    (Or.inr (Or.inr s_p11001))
    (Or.inr s_p11000)
theorem s_p110 : SW D3 E_p110 S_p110 X_p110 :=
  nodeQ hG e3 D4 E_p110 S_p110 X_p110
    (Or.inr (Or.inr s_p1101))
    (Or.inr s_p1100)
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
-- 8582 nodes
theorem s_p1011 : SW D4 E_p1011 S_p1011 X_p1011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p1010 : ℕ := E_p101
def S_p1010 : ℕ := S_p101
def X_p1010 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p101) X_p101
def E_p10101 : ℕ := E_p1010 &&& e4.ez
def S_p10101 : ℕ := S_p1010 + e4.p
def X_p10101 : List ℕ := X_p1010
set_option maxHeartbeats 0 in
-- 5514 nodes
theorem s_p10101 : SW D5 E_p10101 S_p10101 X_p10101 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p10100 : ℕ := E_p1010
def S_p10100 : ℕ := S_p1010
def X_p10100 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p1010) X_p1010
set_option maxHeartbeats 0 in
-- 15721 nodes
theorem s_p10100 : SW D5 E_p10100 S_p10100 X_p10100 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p1010 : SW D4 E_p1010 S_p1010 X_p1010 :=
  nodeQ hG e4 D5 E_p1010 S_p1010 X_p1010
    (Or.inr (Or.inr s_p10101))
    (Or.inr s_p10100)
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
def E_p10011 : ℕ := E_p1001 &&& e4.ez
def S_p10011 : ℕ := S_p1001 + e4.p
def X_p10011 : List ℕ := X_p1001
set_option maxHeartbeats 0 in
-- 5702 nodes
theorem s_p10011 : SW D5 E_p10011 S_p10011 X_p10011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p10010 : ℕ := E_p1001
def S_p10010 : ℕ := S_p1001
def X_p10010 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p1001) X_p1001
set_option maxHeartbeats 0 in
-- 15141 nodes
theorem s_p10010 : SW D5 E_p10010 S_p10010 X_p10010 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p1001 : SW D4 E_p1001 S_p1001 X_p1001 :=
  nodeQ hG e4 D5 E_p1001 S_p1001 X_p1001
    (Or.inr (Or.inr s_p10011))
    (Or.inr s_p10010)
def E_p1000 : ℕ := E_p100
def S_p1000 : ℕ := S_p100
def X_p1000 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p100) X_p100
def E_p10001 : ℕ := E_p1000 &&& e4.ez
def S_p10001 : ℕ := S_p1000 + e4.p
def X_p10001 : List ℕ := X_p1000
set_option maxHeartbeats 0 in
-- 13962 nodes
theorem s_p10001 : SW D5 E_p10001 S_p10001 X_p10001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p10000 : ℕ := E_p1000
def S_p10000 : ℕ := S_p1000
def X_p10000 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p1000) X_p1000
def E_p100001 : ℕ := E_p10000 &&& e5.ez
def S_p100001 : ℕ := S_p10000 + e5.p
def X_p100001 : List ℕ := X_p10000
set_option maxHeartbeats 0 in
-- 10609 nodes
theorem s_p100001 : SW D6 E_p100001 S_p100001 X_p100001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p100000 : ℕ := E_p10000
def S_p100000 : ℕ := S_p10000
def X_p100000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p10000) X_p10000
def E_p1000001 : ℕ := E_p100000 &&& e6.ez
def S_p1000001 : ℕ := S_p100000 + e6.p
def X_p1000001 : List ℕ := X_p100000
set_option maxHeartbeats 0 in
-- 7051 nodes
theorem s_p1000001 : SW D7 E_p1000001 S_p1000001 X_p1000001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p1000000 : ℕ := E_p100000
def S_p1000000 : ℕ := S_p100000
def X_p1000000 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p100000) X_p100000
set_option maxHeartbeats 0 in
-- 14444 nodes
theorem s_p1000000 : SW D7 E_p1000000 S_p1000000 X_p1000000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p100000 : SW D6 E_p100000 S_p100000 X_p100000 :=
  nodeQ hG e6 D7 E_p100000 S_p100000 X_p100000
    (Or.inr (Or.inr s_p1000001))
    (Or.inr s_p1000000)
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
-- 8138 nodes
theorem s_p0111 : SW D4 E_p0111 S_p0111 X_p0111 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0110 : ℕ := E_p011
def S_p0110 : ℕ := S_p011
def X_p0110 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p011) X_p011
set_option maxHeartbeats 0 in
-- 18363 nodes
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
def E_p01011 : ℕ := E_p0101 &&& e4.ez
def S_p01011 : ℕ := S_p0101 + e4.p
def X_p01011 : List ℕ := X_p0101
set_option maxHeartbeats 0 in
-- 5188 nodes
theorem s_p01011 : SW D5 E_p01011 S_p01011 X_p01011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p01010 : ℕ := E_p0101
def S_p01010 : ℕ := S_p0101
def X_p01010 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0101) X_p0101
set_option maxHeartbeats 0 in
-- 15944 nodes
theorem s_p01010 : SW D5 E_p01010 S_p01010 X_p01010 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p0101 : SW D4 E_p0101 S_p0101 X_p0101 :=
  nodeQ hG e4 D5 E_p0101 S_p0101 X_p0101
    (Or.inr (Or.inr s_p01011))
    (Or.inr s_p01010)
def E_p0100 : ℕ := E_p010
def S_p0100 : ℕ := S_p010
def X_p0100 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p010) X_p010
def E_p01001 : ℕ := E_p0100 &&& e4.ez
def S_p01001 : ℕ := S_p0100 + e4.p
def X_p01001 : List ℕ := X_p0100
set_option maxHeartbeats 0 in
-- 13217 nodes
theorem s_p01001 : SW D5 E_p01001 S_p01001 X_p01001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p01000 : ℕ := E_p0100
def S_p01000 : ℕ := S_p0100
def X_p01000 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0100) X_p0100
def E_p010001 : ℕ := E_p01000 &&& e5.ez
def S_p010001 : ℕ := S_p01000 + e5.p
def X_p010001 : List ℕ := X_p01000
set_option maxHeartbeats 0 in
-- 8472 nodes
theorem s_p010001 : SW D6 E_p010001 S_p010001 X_p010001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p010000 : ℕ := E_p01000
def S_p010000 : ℕ := S_p01000
def X_p010000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p01000) X_p01000
def E_p0100001 : ℕ := E_p010000 &&& e6.ez
def S_p0100001 : ℕ := S_p010000 + e6.p
def X_p0100001 : List ℕ := X_p010000
set_option maxHeartbeats 0 in
-- 8545 nodes
theorem s_p0100001 : SW D7 E_p0100001 S_p0100001 X_p0100001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0100000 : ℕ := E_p010000
def S_p0100000 : ℕ := S_p010000
def X_p0100000 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p010000) X_p010000
set_option maxHeartbeats 0 in
-- 16154 nodes
theorem s_p0100000 : SW D7 E_p0100000 S_p0100000 X_p0100000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p010000 : SW D6 E_p010000 S_p010000 X_p010000 :=
  nodeQ hG e6 D7 E_p010000 S_p010000 X_p010000
    (Or.inr (Or.inr s_p0100001))
    (Or.inr s_p0100000)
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
-- 18854 nodes
theorem s_p0011 : SW D4 E_p0011 S_p0011 X_p0011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0010 : ℕ := E_p001
def S_p0010 : ℕ := S_p001
def X_p0010 : List ℕ := cond (Nat.beq e3.fl 0) (e3.em :: X_p001) X_p001
def E_p00101 : ℕ := E_p0010 &&& e4.ez
def S_p00101 : ℕ := S_p0010 + e4.p
def X_p00101 : List ℕ := X_p0010
set_option maxHeartbeats 0 in
-- 13842 nodes
theorem s_p00101 : SW D5 E_p00101 S_p00101 X_p00101 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p00100 : ℕ := E_p0010
def S_p00100 : ℕ := S_p0010
def X_p00100 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0010) X_p0010
def E_p001001 : ℕ := E_p00100 &&& e5.ez
def S_p001001 : ℕ := S_p00100 + e5.p
def X_p001001 : List ℕ := X_p00100
set_option maxHeartbeats 0 in
-- 12652 nodes
theorem s_p001001 : SW D6 E_p001001 S_p001001 X_p001001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p001000 : ℕ := E_p00100
def S_p001000 : ℕ := S_p00100
def X_p001000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p00100) X_p00100
def E_p0010001 : ℕ := E_p001000 &&& e6.ez
def S_p0010001 : ℕ := S_p001000 + e6.p
def X_p0010001 : List ℕ := X_p001000
set_option maxHeartbeats 0 in
-- 9058 nodes
theorem s_p0010001 : SW D7 E_p0010001 S_p0010001 X_p0010001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0010000 : ℕ := E_p001000
def S_p0010000 : ℕ := S_p001000
def X_p0010000 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p001000) X_p001000
set_option maxHeartbeats 0 in
-- 15652 nodes
theorem s_p0010000 : SW D7 E_p0010000 S_p0010000 X_p0010000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p001000 : SW D6 E_p001000 S_p001000 X_p001000 :=
  nodeQ hG e6 D7 E_p001000 S_p001000 X_p001000
    (Or.inr (Or.inr s_p0010001))
    (Or.inr s_p0010000)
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
-- 10909 nodes
theorem s_p00011 : SW D5 E_p00011 S_p00011 X_p00011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p00010 : ℕ := E_p0001
def S_p00010 : ℕ := S_p0001
def X_p00010 : List ℕ := cond (Nat.beq e4.fl 0) (e4.em :: X_p0001) X_p0001
def E_p000101 : ℕ := E_p00010 &&& e5.ez
def S_p000101 : ℕ := S_p00010 + e5.p
def X_p000101 : List ℕ := X_p00010
set_option maxHeartbeats 0 in
-- 10497 nodes
theorem s_p000101 : SW D6 E_p000101 S_p000101 X_p000101 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p000100 : ℕ := E_p00010
def S_p000100 : ℕ := S_p00010
def X_p000100 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p00010) X_p00010
def E_p0001001 : ℕ := E_p000100 &&& e6.ez
def S_p0001001 : ℕ := S_p000100 + e6.p
def X_p0001001 : List ℕ := X_p000100
set_option maxHeartbeats 0 in
-- 8042 nodes
theorem s_p0001001 : SW D7 E_p0001001 S_p0001001 X_p0001001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0001000 : ℕ := E_p000100
def S_p0001000 : ℕ := S_p000100
def X_p0001000 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p000100) X_p000100
set_option maxHeartbeats 0 in
-- 12771 nodes
theorem s_p0001000 : SW D7 E_p0001000 S_p0001000 X_p0001000 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p000100 : SW D6 E_p000100 S_p000100 X_p000100 :=
  nodeQ hG e6 D7 E_p000100 S_p000100 X_p000100
    (Or.inr (Or.inr s_p0001001))
    (Or.inr s_p0001000)
theorem s_p00010 : SW D5 E_p00010 S_p00010 X_p00010 :=
  nodeQ hG e5 D6 E_p00010 S_p00010 X_p00010
    (Or.inr (Or.inr s_p000101))
    (Or.inr s_p000100)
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
-- 8930 nodes
theorem s_p000011 : SW D6 E_p000011 S_p000011 X_p000011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p000010 : ℕ := E_p00001
def S_p000010 : ℕ := S_p00001
def X_p000010 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p00001) X_p00001
def E_p0000101 : ℕ := E_p000010 &&& e6.ez
def S_p0000101 : ℕ := S_p000010 + e6.p
def X_p0000101 : List ℕ := X_p000010
set_option maxHeartbeats 0 in
-- 8371 nodes
theorem s_p0000101 : SW D7 E_p0000101 S_p0000101 X_p0000101 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0000100 : ℕ := E_p000010
def S_p0000100 : ℕ := S_p000010
def X_p0000100 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p000010) X_p000010
set_option maxHeartbeats 0 in
-- 14647 nodes
theorem s_p0000100 : SW D7 E_p0000100 S_p0000100 X_p0000100 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p000010 : SW D6 E_p000010 S_p000010 X_p000010 :=
  nodeQ hG e6 D7 E_p000010 S_p000010 X_p000010
    (Or.inr (Or.inr s_p0000101))
    (Or.inr s_p0000100)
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
def E_p0000011 : ℕ := E_p000001 &&& e6.ez
def S_p0000011 : ℕ := S_p000001 + e6.p
def X_p0000011 : List ℕ := X_p000001
set_option maxHeartbeats 0 in
-- 7502 nodes
theorem s_p0000011 : SW D7 E_p0000011 S_p0000011 X_p0000011 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0000010 : ℕ := E_p000001
def S_p0000010 : ℕ := S_p000001
def X_p0000010 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p000001) X_p000001
set_option maxHeartbeats 0 in
-- 14657 nodes
theorem s_p0000010 : SW D7 E_p0000010 S_p0000010 X_p0000010 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
theorem s_p000001 : SW D6 E_p000001 S_p000001 X_p000001 :=
  nodeQ hG e6 D7 E_p000001 S_p000001 X_p000001
    (Or.inr (Or.inr s_p0000011))
    (Or.inr s_p0000010)
def E_p000000 : ℕ := E_p00000
def S_p000000 : ℕ := S_p00000
def X_p000000 : List ℕ := cond (Nat.beq e5.fl 0) (e5.em :: X_p00000) X_p00000
def E_p0000001 : ℕ := E_p000000 &&& e6.ez
def S_p0000001 : ℕ := S_p000000 + e6.p
def X_p0000001 : List ℕ := X_p000000
set_option maxHeartbeats 0 in
-- 18362 nodes
theorem s_p0000001 : SW D7 E_p0000001 S_p0000001 X_p0000001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p0000000 : ℕ := E_p000000
def S_p0000000 : ℕ := S_p000000
def X_p0000000 : List ℕ := cond (Nat.beq e6.fl 0) (e6.em :: X_p000000) X_p000000
def E_p00000001 : ℕ := E_p0000000 &&& e7.ez
def S_p00000001 : ℕ := S_p0000000 + e7.p
def X_p00000001 : List ℕ := X_p0000000
set_option maxHeartbeats 0 in
-- 9343 nodes
theorem s_p00000001 : SW D8 E_p00000001 S_p00000001 X_p00000001 :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)
def E_p00000000 : ℕ := E_p0000000
def S_p00000000 : ℕ := S_p0000000
def X_p00000000 : List ℕ := cond (Nat.beq e7.fl 0) (e7.em :: X_p0000000) X_p0000000
set_option maxHeartbeats 0 in
-- 17215 nodes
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

end Q7

#print axioms Q7.closure_le_q
#print axioms Q7.closure_le_qc
#print axioms Q7.closure_sum_q
#print axioms Q7.closed_out


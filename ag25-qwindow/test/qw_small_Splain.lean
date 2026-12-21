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

namespace Splain
open AG25C AG25M AG25V AG25QW

def m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
set_option maxRecDepth 100000
def c : ℕ := 2
def NK : ℕ := 1
def d : ℕ := 12
def b : ℕ := 39
def P0 : ℕ := 0x100000000000000_0000040000000008_0000000000000000_0000000000000000_0000008000000001_0000000000000000_0000000000000800_0000001000000000_2000000000000000_0000800000000100_0000000000000000_0400000000000000_0000100000000000_0000000000000000_0080000000000000_0000000000000004_0000000000000000_0010000000000003
def P1 : ℕ := 0
def P2 : ℕ := 0x100000000020000_0000040000000000_0000000000000000_0020000000004000_0000000000000001_0000000000000000_0004000000000000_0000000000000000_2000000000400000_0000800000000000_0000000000000000_0400000000000000_0000100000000020_0000000000000000_0080000000010000_0000020000000000_0000000000000000_0010000000002000
def P3 : ℕ := 0x8_0000000000000000_0000000000000000_0000000000000001_0000000000000000_0004000000000000_0000000000000000_2000000000000000_0000000000000000_0000000000000000_0400000000080000_0000000000000000_0000000000000000_0080000000000000_0000000000000000_0000000008000000_0010000000000000
def P4 : ℕ := 0x100000000020000_0000040000000000_0000000000000000_0000000000004000_0000008000000001_0000000000000000_0000000000000000_0000001000000000_2000000000400000_0000000000000000_0000000200000000_0400000000000000_0000000000000020_0000000040000000_0080000000010000_0000000000000000_0000000008000000_0010000000002000
def P5 : ℕ := 0x100000000000000_0000040000000000_0000000010000000_0000000000000000_0000008000000000_0000000002000000_0000000000000800_0000000000000000_2000000000400000_0000800000000000_0000000000000000_0400000000080000_0000000000000000_0000000000040000_0080000000010000_0000000000000004_0000000000000000_0010000000000000
def P6 : ℕ := 0x100000000000000_0000040000000000_0000000010000000_0000000000000000_0000000000000001_0000000002000000_0000000000000000_0000001000000000_2000000000400000_0000000000000100_0000000000000000_0400000000080000_0000100000000000_0000000000000000_0080000000000000_0000000000000004_0000000000000000_0000000000002000
def P7 : ℕ := 0x10000000_0000000000000000_0000000000000001_0000000000000000_0000000000000800_0000000000000000_2000000000000000_0000000000000100_0000000000000000_0400000000000000_0000000000000020_0000000000000000_0000000000000000_0000000000000004_0000000000000000_0010000000000000
def P8 : ℕ := 0x100000000020000_0000040000000000_0000000010000000_0000000000004000_0000008000000001_0000000002000000_0004000000000800_0000001000000000_2000000000000000_0000800000000100_0000000200000000_0000000000080000_0000100000000020_0000000000000000_0080000000010000_0000020000000000_0000000008000000_0010000000002000
def P9 : ℕ := 0x100000000020000_0000040000000000_0000000010000000_0020000000004000_0000008000000001_0000000000000000_0004000000000800_0000001000000000_0000000000400000_0000800000000100_0000000000000000_0400000000080000_0000100000000000_0000000040000000_0080000000010000_0000000000000004_0000000008000000_0010000000002000
def P10 : ℕ := 0x100000000020000_0000000000000000_0000000010000000_0020000000004000_0000000000000001_0000000000000000_0000000000000000_0000001000000000_2000000000400000_0000800000000000_0000000200000000_0000000000000000_0000100000000000_0000000040000000_0080000000010000_0000020000000000_0000000008000000_0010000000000000
def P11 : ℕ := 0x100000000020000_0000000000000000_0000000010000000_0020000000000000_0000008000000001_0000000000000000_0004000000000000_0000001000000000_2000000000000000_0000800000000000_0000000000000000_0400000000000000_0000000000000020_0000000040000000_0080000000010000_0000020000000000_0000000008000000_0000000000002000
def P12 : ℕ := 0x100000000020000_0000000000000008_0000000010000000_0000000000004000_0000008000000001_0000000002000000_0004000000000800_0000001000000000_0000000000400000_0000800000000000_0000000200000000_0400000000080000_0000100000000020_0000000040000000_0080000000000000_0000020000000004_0000000000000000_0010000000002000
def P13 : ℕ := 0x100000000000000_0000000000000008_0000000010000000_0000000000000000_0000008000000001_0000000000000000_0000000000000800_0000000000000000_2000000000400000_0000000000000100_0000000000000000_0400000000080000_0000100000000000_0000000000000000_0000000000010000_0000000000000000_0000000000000000_0010000000002000
def P14 : ℕ := 0x100000000020000_0000000000000008_0000000010000000_0020000000004000_0000008000000000_0000000002000000_0004000000000000_0000001000000000_2000000000400000_0000800000000100_0000000200000000_0400000000000000_0000100000000020_0000000000000000_0080000000010000_0000000000000004_0000000008000000_0010000000002000
def P15 : ℕ := 0x100000000000000_0000040000000000_0000000010000000_0020000000000000_0000008000000001_0000000000000000_0004000000000000_0000001000000000_0000000000400000_0000000000000000_0000000200000000_0400000000000000_0000100000000020_0000000000000000_0080000000010000_0000020000000000_0000000008000000_0010000000000000
def P16 : ℕ := 0x100000000000000_0000040000000008_0000000010000000_0000000000004000_0000008000000001_0000000002000000_0004000000000800_0000000000000000_2000000000400000_0000800000000100_0000000200000000_0400000000000000_0000100000000000_0000000040000000_0080000000010000_0000020000000004_0000000008000000_0000000000002000
def P17 : ℕ := 0x100000000000000_0000040000000008_0000000010000000_0020000000004000_0000008000000001_0000000000000000_0004000000000000_0000001000000000_2000000000400000_0000800000000100_0000000200000000_0000000000080000_0000000000000020_0000000040000000_0080000000010000_0000020000000004_0000000000000000_0010000000002000
def P18 : ℕ := 0x100000000000000_0000040000000008_0000000010000000_0020000000004000_0000008000000000_0000000002000000_0000000000000800_0000001000000000_2000000000400000_0000800000000100_0000000000000000_0400000000080000_0000100000000020_0000000040000000_0080000000000000_0000020000000000_0000000008000000_0010000000002000
def P19 : ℕ := 0x100000000000000_0000040000000008_0000000010000000_0020000000004000_0000000000000001_0000000002000000_0004000000000800_0000001000000000_2000000000000000_0000800000000000_0000000200000000_0400000000080000_0000100000000020_0000000040000000_0000000000010000_0000000000000004_0000000008000000_0010000000002000
def P20 : ℕ := 0x20000_0000040000000008_0000000010000000_0000000000004000_0000008000000001_0000000002000000_0004000000000000_0000001000000000_2000000000400000_0000800000000100_0000000000000000_0400000000080000_0000100000000020_0000000040000000_0000000000010000_0000020000000004_0000000008000000_0010000000000000
def P21 : ℕ := 0x20000_0000040000000008_0000000010000000_0020000000004000_0000008000000001_0000000000000000_0000000000000800_0000001000000000_2000000000400000_0000800000000000_0000000200000000_0400000000080000_0000100000000020_0000000000000000_0080000000010000_0000020000000004_0000000008000000_0000000000002000
def P22 : ℕ := 0x20000_0000040000000000_0000000010000000_0020000000004000_0000008000000000_0000000000000000_0004000000000000_0000001000000000_2000000000000000_0000000000000000_0000000200000000_0400000000000000_0000100000000000_0000000040000000_0080000000010000_0000020000000000_0000000000000000_0010000000002000
def P23 : ℕ := 0x40000000008_0000000010000000_0000000000000000_0000000000000001_0000000002000000_0000000000000800_0000001000000000_0000000000400000_0000800000000100_0000000000000000_0400000000000000_0000000000000000_0000000000000000_0080000000010000_0000000000000000_0000000000000000_0010000000002000
def P24 : ℕ := 0x20000_0000040000000000_0000000010000000_0020000000000000_0000008000000001_0000000000000000_0004000000000000_0000000000000000_2000000000400000_0000800000000000_0000000200000000_0000000000000000_0000100000000020_0000000040000000_0080000000000000_0000000000000000_0000000008000000_0010000000002000
def PR : List ℕ := [P0,P1,P2,P3,P4,P5,P6,P7,P8,P9,P10,P11,P12,P13,P14,P15,P16,P17,P18,P19,P20,P21,P22,P23,P24]
/-- table k (k < NK); table NK is the window table `Wq` -/
abbrev T : ℕ → Fin 25 → ℕ → ℕ := TV PR c (NK + 1)
/-- the window table -/
abbrev Wq : Fin 25 → ℕ → ℕ := T NK
def capL : List ℕ := [5,50]
/-- cap of table k; `cap NK = QCAP` -/
def cap (k : ℕ) : ℕ := capL.getD k 0
def QCAP : ℕ := 50
theorem hQCAP : cap NK = QCAP := by decide +kernel
def A : Finset (Fin 25) := Finset.univ.filter fun i => i ∉ (∅ : Finset (Fin 25))
def F : Finset (Fin 25) := ∅
def Lout : List (Fin 25) := []
def KM : ℕ := 0x7fffffffff
def C : ℕ := 33140730
def H : ℕ := 33558528
def HM : ℕ := 4096
def HQ : ℕ := 33554432
def G : ℕ := guardR c (c + 11) (NK + 1 + 1)
def E0 : ℕ := EX b (fun _ => True)
def R24 : ℕ := P24
def R23 : ℕ := P23 + R24
def R22 : ℕ := P22 + R23
def R21 : ℕ := P21 + R22
def R20 : ℕ := P20 + R21
def R19 : ℕ := P19 + R20
def R18 : ℕ := P18 + R19
def R17 : ℕ := P17 + R18
def R16 : ℕ := P16 + R17
def R15 : ℕ := P15 + R16
def R14 : ℕ := P14 + R15
def R13 : ℕ := P13 + R14
def R12 : ℕ := P12 + R13
def R11 : ℕ := P11 + R12
def R10 : ℕ := P10 + R11
def R9 : ℕ := P9 + R10
def R8 : ℕ := P8 + R9
def R7 : ℕ := P7 + R8
def R6 : ℕ := P6 + R7
def R5 : ℕ := P4 + R6
def R4 : ℕ := P3 + R5
def R3 : ℕ := P2 + R4
def R2 : ℕ := P1 + R3
def R1 : ℕ := P5 + R2
def R0 : ℕ := P0 + R1
def e0 : Ent := ⟨0, 0, EX b (fun j => okN m 0 j), EX b (fun j => ¬ okN m 0 j), P0, R0⟩
def e1 : Ent := ⟨5, 0, EX b (fun j => okN m 5 j), EX b (fun j => ¬ okN m 5 j), P5, R1⟩
def e2 : Ent := ⟨1, 0, EX b (fun j => okN m 1 j), EX b (fun j => ¬ okN m 1 j), P1, R2⟩
def e3 : Ent := ⟨2, 0, EX b (fun j => okN m 2 j), EX b (fun j => ¬ okN m 2 j), P2, R3⟩
def e4 : Ent := ⟨3, 0, EX b (fun j => okN m 3 j), EX b (fun j => ¬ okN m 3 j), P3, R4⟩
def e5 : Ent := ⟨4, 0, EX b (fun j => okN m 4 j), EX b (fun j => ¬ okN m 4 j), P4, R5⟩
def e6 : Ent := ⟨6, 0, EX b (fun j => okN m 6 j), EX b (fun j => ¬ okN m 6 j), P6, R6⟩
def e7 : Ent := ⟨7, 0, EX b (fun j => okN m 7 j), EX b (fun j => ¬ okN m 7 j), P7, R7⟩
def e8 : Ent := ⟨8, 0, EX b (fun j => okN m 8 j), EX b (fun j => ¬ okN m 8 j), P8, R8⟩
def e9 : Ent := ⟨9, 0, EX b (fun j => okN m 9 j), EX b (fun j => ¬ okN m 9 j), P9, R9⟩
def e10 : Ent := ⟨10, 0, EX b (fun j => okN m 10 j), EX b (fun j => ¬ okN m 10 j), P10, R10⟩
def e11 : Ent := ⟨11, 0, EX b (fun j => okN m 11 j), EX b (fun j => ¬ okN m 11 j), P11, R11⟩
def e12 : Ent := ⟨12, 0, EX b (fun j => okN m 12 j), EX b (fun j => ¬ okN m 12 j), P12, R12⟩
def e13 : Ent := ⟨13, 0, EX b (fun j => okN m 13 j), EX b (fun j => ¬ okN m 13 j), P13, R13⟩
def e14 : Ent := ⟨14, 0, EX b (fun j => okN m 14 j), EX b (fun j => ¬ okN m 14 j), P14, R14⟩
def e15 : Ent := ⟨15, 0, EX b (fun j => okN m 15 j), EX b (fun j => ¬ okN m 15 j), P15, R15⟩
def e16 : Ent := ⟨16, 0, EX b (fun j => okN m 16 j), EX b (fun j => ¬ okN m 16 j), P16, R16⟩
def e17 : Ent := ⟨17, 0, EX b (fun j => okN m 17 j), EX b (fun j => ¬ okN m 17 j), P17, R17⟩
def e18 : Ent := ⟨18, 0, EX b (fun j => okN m 18 j), EX b (fun j => ¬ okN m 18 j), P18, R18⟩
def e19 : Ent := ⟨19, 0, EX b (fun j => okN m 19 j), EX b (fun j => ¬ okN m 19 j), P19, R19⟩
def e20 : Ent := ⟨20, 0, EX b (fun j => okN m 20 j), EX b (fun j => ¬ okN m 20 j), P20, R20⟩
def e21 : Ent := ⟨21, 0, EX b (fun j => okN m 21 j), EX b (fun j => ¬ okN m 21 j), P21, R21⟩
def e22 : Ent := ⟨22, 0, EX b (fun j => okN m 22 j), EX b (fun j => ¬ okN m 22 j), P22, R22⟩
def e23 : Ent := ⟨23, 0, EX b (fun j => okN m 23 j), EX b (fun j => ¬ okN m 23 j), P23, R23⟩
def e24 : Ent := ⟨24, 0, EX b (fun j => okN m 24 j), EX b (fun j => ¬ okN m 24 j), P24, R24⟩
def D25 : List Ent := []
def D24 : List Ent := e24 :: D25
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
set_option maxHeartbeats 0 in
-- 1 nodes
theorem s_proot : SW D0 E_proot S_proot X_proot :=
  mainQW hG hHM hHQ _ _ _ _ (by decide +kernel)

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

/-- hub form: `∀ i, (∀ j ∈ cols V, ok i j) → i ∈ V` -/
theorem closed_plain (V : Finset (Fin 25))
    (h : ∀ i : Fin 25, (∀ j ∈ colsF m V, (m.getD i.val 0).testBit j.val = false) → i ∈ V) :
    closedA m A V ∧ ∀ i ∈ F, i ∉ V :=
  ⟨fun i _ hi => h i hi, fun i hi => by simp [F] at hi⟩

/-- hub form: `∀ i, cols V ⊆ cols {i} → i ∈ V` -/
theorem closed_sub (V : Finset (Fin 25)) (h : ∀ i : Fin 25, colsF m V ⊆ colsF m {i} → i ∈ V) :
    closedA m A V ∧ ∀ i ∈ F, i ∉ V := by
  refine closed_plain V (fun i hi => h i ?_)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, forall_eq]
  exact hi j hj

end Splain

#print axioms Splain.closure_le_q
#print axioms Splain.closure_le_qc


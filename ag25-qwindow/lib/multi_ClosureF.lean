/-!
# AG25 closure lemma, many tables in one DFS (namespace AG25M)

Appended after `Closure.lean` (uses `AG25C`).  `NK` integer tables `T k` (k < NK) are packed into one
table `TT d NK T` (field k of width `d + 1` holds `T k i j`); the row DFS `dfsM` is the one of
`AG25C.dfs`, but its bound test reads all NK column-restricted sums at once
(`x % KM` sums the 30 column fields, then a SWAR test: field k + (2^d - 1 - cap k) has bit d clear for
every k).  A branch is pruned only when every table is under its cap; a table that is under its cap
at a node stays so below it (the bound only decreases).  Result:
`∀ closed V, ∀ k < NK, load m (T k) V ≤ cap k`.

Kernel-speed version (2026-12-19, work/scratch/kernel-speed/REPORT.md): the DFS functions are written with
primitive `Nat.*` operations and `Bool.rec` (no instance / `cond` / `and` unfoldings per node), the bound
test of each child is done in its parent BEFORE the `anyZ` walk (look-ahead: a pruned child costs one test,
no recursion step), and `main`/`mainM`/`mainQW` keep their names and argument order, so generated leaf
theorems are unchanged.  Same theorems, same axioms.
-/

namespace AG25M
open AG25C

/-- the NK tables packed into one: field `k` (width `d + 1`) of cell `(i, j)` is `T k i j` -/
def TT (d NK : ℕ) (T : ℕ → Fin 25 → ℕ → ℕ) (i : Fin 25) (j : ℕ) : ℕ :=
  pk (d + 1) (fun k => T k i j) NK

/-- the multi-table DFS with look-ahead (kernel-friendly form: primitive `Nat.*` operations and
`Bool.rec`).  `dfsL rs E S X` is called only on a state whose own bound test failed; the bound test
of each child (`S' + Rof rs'` under `E'`, i.e. `S + R` / `S + (R - p)`) is done here, so a pruned
child costs one SWAR test and no recursion step. -/
def dfsL (KM C H : ℕ) : List Ent → ℕ → ℕ → List ℕ → Bool :=
  @List.rec Ent (fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ => false)
    (fun e _ ih E S X =>
      @Bool.rec (fun _ => Bool) false
        (@Bool.rec (fun _ => Bool)
          (@Bool.rec (fun _ => Bool) (ih E S X) true
            (Nat.beq (Nat.land (Nat.add (Nat.mod (Nat.land (Nat.add S (Nat.sub e.R e.p)) E) KM) C) H) 0))
          (@Bool.rec (fun _ => Bool)
            (@Bool.rec (fun _ => Bool) (ih E S (e.em :: X)) true
              (Nat.beq (Nat.land (Nat.add (Nat.mod (Nat.land (Nat.add S (Nat.sub e.R e.p)) E) KM) C) H) 0))
            true (Nat.beq (Nat.land E e.em) 0))
          (Nat.beq e.fl 0))
        (@Bool.rec (fun _ => Bool)
          (@Bool.rec (fun _ => Bool)
            (@Bool.rec (fun _ => Bool) (ih (Nat.land E e.ez) (Nat.add S e.p) X) true
              (anyZ (Nat.land E e.ez) X))
            true
            (Nat.beq (Nat.land (Nat.add (Nat.mod (Nat.land (Nat.add S e.R) (Nat.land E e.ez)) KM) C) H) 0))
          true (Nat.beq e.fl 2)))

/-- the multi-table DFS: the root's bound test, then `dfsL` -/
def dfsM (KM C H : ℕ) (rs : List Ent) (E S : ℕ) (X : List ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (dfsL KM C H rs E S X) true
    (Nat.beq (Nat.land (Nat.add (Nat.mod (Nat.land (Nat.add S (Rof rs)) E) KM) C) H) 0)

lemma brec_nodeL (f2 t1 az f0 z0 t2 i1 i2 i3 : Bool) :
    @Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool)
        (@Bool.rec (fun _ => Bool) i3 true t2)
        (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) i2 true t2) true z0) f0)
      (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) i1 true az) true t1)
        true f2) =
    and (cond f2 true (cond t1 true (cond az true i1)))
      (cond f0 (cond z0 true (cond t2 true i2)) (cond t2 true i3)) := by
  cases f2 <;> cases t1 <;> cases az <;> cases f0 <;> cases z0 <;> cases t2 <;> rfl

lemma dfsL_cons (KM C H : ℕ) (e : Ent) (rs : List Ent) (E S : ℕ) (X : List ℕ) :
    dfsL KM C H (e :: rs) E S X =
      and
        (cond (Nat.beq e.fl 2) true
          (cond (Nat.beq ((((S + e.R) &&& (E &&& e.ez)) % KM + C) &&& H) 0) true
            (cond (anyZ (E &&& e.ez) X) true
              (dfsL KM C H rs (E &&& e.ez) (S + e.p) X))))
        (cond (Nat.beq e.fl 0)
          (cond (Nat.beq (E &&& e.em) 0) true
            (cond (Nat.beq ((((S + (e.R - e.p)) &&& E) % KM + C) &&& H) 0) true
              (dfsL KM C H rs E S (e.em :: X))))
          (cond (Nat.beq ((((S + (e.R - e.p)) &&& E) % KM + C) &&& H) 0) true
            (dfsL KM C H rs E S X))) :=
  brec_nodeL _ _ _ _ _ _ _ _ _

lemma dfsM_eq (KM C H : ℕ) (rs : List Ent) (E S : ℕ) (X : List ℕ) :
    dfsM KM C H rs E S X =
      cond (Nat.beq ((((S + Rof rs) &&& E) % KM + C) &&& H) 0) true (dfsL KM C H rs E S X) :=
  brec_cond _ _ _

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

/-- a passed SWAR test at a state proves `SoundP` there -/
lemma sound_of_test {m : List ℕ} {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T) (rs : List Ent) (E S : ℕ) (X : List ℕ)
    (hb : Nat.beq ((((S + Rof rs) &&& E) % KM + C) &&& H) 0 = true) :
    SoundP m b (TT d NK T) A F (QM m NK cap T) rs E S X := by
  intro hwf I hinv V _ _ hIV hV
  exact bound_caseM hG hwf hinv hb V hIV hV

/-- `dfsL = true` is sound -/
theorem mainL {m : List ℕ} {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T) :
    ∀ (rs : List Ent) (E S : ℕ) (X : List ℕ), dfsL KM C H rs E S X = true →
      SoundP m b (TT d NK T) A F (QM m NK cap T) rs E S X
  | [], E, S, X, h => absurd (show false = true from h) Bool.false_ne_true
  | e :: rs, E, S, X, h => by
    rw [dfsL_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro hwf
    have hR : e.R = e.p + Rof rs := (WF_tail hwf).2.2.2
    have hRp : e.R - e.p = Rof rs := by omega
    refine nodeM hG e rs E S X ?_ ?_ hwf
    · cases hf : Nat.beq e.fl 2
      · rw [hf] at h1
        cases ht : Nat.beq ((((S + e.R) &&& (E &&& e.ez)) % KM + C) &&& H) 0
        · rw [ht] at h1
          cases ha : anyZ (E &&& e.ez) X
          · rw [ha] at h1
            exact Or.inr (Or.inr (mainL hG rs _ _ _ h1))
          · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr (sound_of_test hG rs _ _ _ ?_))
          rw [hR, ← Nat.add_assoc] at ht
          exact ht
      · exact Or.inl (Nat.eq_of_beq_eq_true hf)
    · cases hf : Nat.beq e.fl 0
      · rw [hf] at h2
        cases ht : Nat.beq ((((S + (e.R - e.p)) &&& E) % KM + C) &&& H) 0
        · rw [ht] at h2
          exact Or.inr (mainL hG rs _ _ _ h2)
        · refine Or.inr (sound_of_test hG rs _ _ _ ?_)
          rw [hRp] at ht
          exact ht
      · rw [hf] at h2
        cases hz : Nat.beq (E &&& e.em) 0
        · rw [hz] at h2
          cases ht : Nat.beq ((((S + (e.R - e.p)) &&& E) % KM + C) &&& H) 0
          · rw [ht] at h2
            exact Or.inr (mainL hG rs _ _ _ h2)
          · refine Or.inr (sound_of_test hG rs _ _ _ ?_)
            rw [hRp] at ht
            exact ht
        · exact Or.inl ⟨Nat.eq_of_beq_eq_true hf, Nat.eq_of_beq_eq_true hz⟩

/-- `dfsM = true` is sound -/
theorem mainM {m : List ℕ} {b d NK KM C H : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T)
    (rs : List Ent) (E S : ℕ) (X : List ℕ) (h : dfsM KM C H rs E S X = true) :
    SoundP m b (TT d NK T) A F (QM m NK cap T) rs E S X := by
  rw [dfsM_eq] at h
  cases ht : Nat.beq ((((S + Rof rs) &&& E) % KM + C) &&& H) 0
  · rw [ht, Bool.cond_false] at h
    exact mainL hG rs E S X h
  · exact sound_of_test hG rs E S X ht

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

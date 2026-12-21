/-!
# AG25 multi-table closure with a cell-count WINDOW (namespace AG25W)

Appended after `Closure.lean` (AG25C), `multi_Closure.lean` (AG25M) and `MultiV.lean` (AG25V).
`dfsMW` is `AG25M.dfsM` plus a counter `n = |I \ {18}|` of the included rows.  Inner nodes prune by
dfsM's SWAR weight bound only (sound for every V below the node, so also for those in the window);
at a full leaf (all rows decided, V = I) the SWAR load test is applied only when
`lo ≤ n · |cols I| ≤ hi` (`|cols I| = (E / KM) % KM`), so the result is

    ∀ V closed, lo ≤ |V \ {18}| · |cols V| ≤ hi → ∀ k < NK, load m (T k) V ≤ cap k.

Tables over their cap on closed sets OUTSIDE the window are fine: such leaves accept.
-/

namespace AG25W
open AG25C AG25M AG25V

/-- 0 for row 18, else 1 -/
def c18 (e : Ent) : ℕ := cond (Nat.beq e.r.val 18) 0 1

/-- rows of V other than 18 -/
def cnt (V : Finset (Fin 25)) : ℕ := (V.erase 18).card

/-- the window DFS: `n` = |I \ {18}| -/
def dfsMW (KM C H lo hi : ℕ) : List Ent → ℕ → ℕ → List ℕ → ℕ → Bool :=
  @List.rec Ent (fun _ => ℕ → ℕ → List ℕ → ℕ → Bool)
    (fun E S _ n => cond (Nat.ble lo (n * ((E / KM) % KM)) && Nat.ble (n * ((E / KM) % KM)) hi)
      (Nat.beq (((S &&& E) % KM + C) &&& H) 0) true)
    (fun e _ ih E S X n =>
      cond (Nat.beq ((((S + e.R) &&& E) % KM + C) &&& H) 0) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true (ih (E &&& e.ez) (S + e.p) X (n + c18 e))))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (ih E S (e.em :: X) n))
            (ih E S X n))))

/-- `SoundP` restricted to the window, with the row counter -/
def SoundMW (m : List ℕ) (b lo hi : ℕ) (T : Fin 25 → ℕ → ℕ) (A F : Finset (Fin 25))
    (Q : Finset (Fin 25) → Prop) (rs : List Ent) (E S : ℕ) (X : List ℕ) (n : ℕ) : Prop :=
  WF m b T A F rs → ∀ I, Inv m b T A rs I E S X → n = cnt I →
    ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) → I ⊆ V → V ⊆ I ∪ rowsF rs →
      lo ≤ cnt V * (colsF m V).card → cnt V * (colsF m V).card ≤ hi → Q V

lemma pk_scaleW (b K : ℕ) (g : ℕ → ℕ) : ∀ n, pk b (fun j => K * g j) n = K * pk b g n
  | 0 => by simp [pk]
  | n + 1 => by
    simp only [pk]
    rw [pk_scaleW b K (fun j => g (j + 1)) n]
    ring

lemma EX_countW (b : ℕ) (hb : 30 < 2 ^ b - 1) (P : ℕ → Prop) [DecidablePred P] :
    (EX b P / (2 ^ b - 1)) % (2 ^ b - 1) = ∑ j ∈ Finset.range 30, if P j then 1 else 0 := by
  have h : EX b P = (2 ^ b - 1) * pk b (fun j => if P j then 1 else 0) 30 := by
    unfold EX
    rw [← pk_scaleW]
    apply pk_congr
    intro j _
    split_ifs <;> simp
  rw [h, Nat.mul_div_cancel_left _ (by omega), pk_mod]
  calc ∑ j ∈ Finset.range 30, (if P j then 1 else 0) ≤ ∑ j ∈ Finset.range 30, 1 :=
        Finset.sum_le_sum (fun j _ => by split_ifs <;> simp)
    _ = 30 := by simp
    _ < _ := hb

lemma card_colsFW (m : List ℕ) (V : Finset (Fin 25)) :
    (colsF m V).card = ∑ j ∈ Finset.range 30, if colP m V j then 1 else 0 := by
  rw [Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j => if colP m V j then 1 else 0) 30

lemma cnt_insert (e : Ent) (I : Finset (Fin 25)) (h : e.r ∉ I) :
    cnt (insert e.r I) = cnt I + c18 e := by
  unfold cnt c18
  by_cases h18 : e.r = 18
  · have : Nat.beq e.r.val 18 = true := by rw [h18]; rfl
    rw [this, h18, Finset.erase_insert_eq_erase]; simp
  · have : Nat.beq e.r.val 18 = false := by
      cases hb : Nat.beq e.r.val 18
      · rfl
      · exfalso; apply h18; exact Fin.ext (Nat.eq_of_beq_eq_true hb)
    rw [this, Finset.erase_insert_of_ne h18, Finset.card_insert_of_notMem]
    · rfl
    · intro hm; exact h (Finset.mem_of_mem_erase hm)

set_option maxHeartbeats 1000000 in
/-- one node (copy of `AG25M.node_soundP`, with the counter) -/
lemma nodeMW {m b lo hi T A F} {Q : Finset (Fin 25) → Prop} (hpos : 0 < 2 ^ b - 1)
    (e : Ent) (rs : List Ent) (E S : ℕ) (X : List ℕ) (n : ℕ)
    (hin : e.fl = 2 ∨ anyZ (E &&& e.ez) X = true ∨
      SoundMW m b lo hi T A F Q rs (E &&& e.ez) (S + e.p) X (n + c18 e))
    (hex : (e.fl = 0 ∧ E &&& e.em = 0) ∨
      SoundMW m b lo hi T A F Q rs E S (cond (Nat.beq e.fl 0) (e.em :: X) X) n) :
    SoundMW m b lo hi T A F Q (e :: rs) E S X n := by
  intro hwf I hinv hn V hcl hF hIV hV hlo hhi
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
    · have hsub : V ⊆ insert e.r I ∪ rowsF rs := by
        intro v hv
        rcases Finset.mem_union.1 (hV hv) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
        · rw [rowsF_cons] at h
          rcases Finset.mem_insert.1 h with h | h
          · exact Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _)
          · exact Finset.mem_union_right _ h
      have hinv' : Inv m b T A rs (insert e.r I) (E &&& e.ez) (S + e.p) X := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hE, hez, EX_and]
          apply EX_congr
          intro j
          simp only [colP, Finset.forall_mem_insert]
          exact and_comm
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
      have hn' : n + c18 e = cnt (insert e.r I) := by rw [cnt_insert e I hrI, hn]
      exact hs hwf' (insert e.r I) hinv' hn' V hcl hF hI'V hsub hlo hhi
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
    · have hinv' : Inv m b T A rs I E S (cond (Nat.beq e.fl 0) (e.em :: X) X) := by
        refine ⟨hE, hS, hdis', ?_⟩
        cases hfb : Nat.beq e.fl 0
        · simpa [hfb] using hXold
        · simp only [Bool.cond_true]
          intro em hem'
          rcases List.mem_cons.1 hem' with h | h
          · exact ⟨e.r, hfl0 (Nat.eq_of_beq_eq_true hfb), hrI, hnr, h ▸ hem⟩
          · exact hXold em h
      exact hs hwf' I hinv' hn V hcl hF hIV hV' hlo hhi

/-- a full leaf: V = I, window test, then the SWAR test -/
lemma leafMW {m : List ℕ} {b d NK KM C H lo hi : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T) (hb30 : 30 < 2 ^ b - 1)
    (E S : ℕ) (X : List ℕ) (n : ℕ)
    (h : cond (Nat.ble lo (n * ((E / KM) % KM)) && Nat.ble (n * ((E / KM) % KM)) hi)
      (Nat.beq (((S &&& E) % KM + C) &&& H) 0) true = true) :
    SoundMW m b lo hi (TT d NK T) A F (QM m NK cap T) [] E S X n := by
  intro hwf I hinv hn V _ _ hIV hV hlo hhi
  have hVI : V = I := by
    apply Finset.Subset.antisymm _ hIV
    intro v hv
    simpa [rowsF] using hV hv
  have hc : (E / KM) % KM = (colsF m V).card := by
    rw [hVI, card_colsFW, hG.hKM, hinv.1, EX_countW b hb30]
  rw [hc, hn, ← hVI] at h
  have hw : (Nat.ble lo (cnt V * (colsF m V).card) && Nat.ble (cnt V * (colsF m V).card) hi)
      = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hlo, hhi⟩
  rw [hw] at h
  apply bound_caseM hG hwf hinv _ V hIV hV
  simpa [Rof] using h

/-- `dfsMW = true` is sound -/
theorem mainMW {m : List ℕ} {b d NK KM C H lo hi : ℕ} {cap : ℕ → ℕ} {T : ℕ → Fin 25 → ℕ → ℕ}
    {A F : Finset (Fin 25)} (hG : Good b d NK KM C H cap T) (hb30 : 30 < 2 ^ b - 1) :
    ∀ (rs : List Ent) (E S : ℕ) (X : List ℕ) (n : ℕ), dfsMW KM C H lo hi rs E S X n = true →
      SoundMW m b lo hi (TT d NK T) A F (QM m NK cap T) rs E S X n
  | [], E, S, X, n, h => leafMW hG hb30 E S X n h
  | e :: rs, E, S, X, n, h => by
    change cond (Nat.beq ((((S + e.R) &&& E) % KM + C) &&& H) 0) true
        (and
          (cond (Nat.beq e.fl 2) true
            (cond (anyZ (E &&& e.ez) X) true
              (dfsMW KM C H lo hi rs (E &&& e.ez) (S + e.p) X (n + c18 e))))
          (cond (Nat.beq e.fl 0)
            (cond (Nat.beq (E &&& e.em) 0) true (dfsMW KM C H lo hi rs E S (e.em :: X) n))
            (dfsMW KM C H lo hi rs E S X n))) = true at h
    cases hb : Nat.beq ((((S + e.R) &&& E) % KM + C) &&& H) 0
    · rw [hb] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine nodeMW (m := m) (lo := lo) (hi := hi) (T := TT d NK T) (A := A) (F := F)
        (Q := QM m NK cap T) hG.hpos e rs E S X n ?_ ?_
      · cases hf : Nat.beq e.fl 2
        · rw [hf] at h1
          cases ha : anyZ (E &&& e.ez) X
          · rw [ha] at h1
            exact Or.inr (Or.inr (mainMW hG hb30 rs _ _ _ _ h1))
          · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Nat.eq_of_beq_eq_true hf)
      · cases hf : Nat.beq e.fl 0
        · rw [hf] at h2
          exact Or.inr (mainMW hG hb30 rs _ _ _ _ h2)
        · rw [hf] at h2
          cases hz : Nat.beq (E &&& e.em) 0
          · rw [hz] at h2
            exact Or.inr (mainMW hG hb30 rs _ _ _ _ h2)
          · exact Or.inl ⟨Nat.eq_of_beq_eq_true hf, Nat.eq_of_beq_eq_true hz⟩
    · intro hwf I hinv _ V _ _ hIV hV _ _
      apply bound_caseM hG hwf hinv _ V hIV hV
      have hR : Rof (e :: rs) = e.R := rfl
      rw [hR]
      exact hb

/-- root: from `SoundMW` at the full list to the window statement -/
theorem rootMW {m : List ℕ} {b lo hi : ℕ} {T : Fin 25 → ℕ → ℕ} {A F : Finset (Fin 25)}
    {Q : Finset (Fin 25) → Prop} (D : List Ent) (E0 : ℕ)
    (hE0 : E0 = EX b (fun _ => True)) (hcov : ∀ i : Fin 25, i ∈ D.map Ent.r)
    (hwf : WF m b T A F D) (hs : SoundMW m b lo hi T A F Q D E0 0 [] 0) :
    ∀ V : Finset (Fin 25), closedA m A V → (∀ i ∈ F, i ∉ V) →
      lo ≤ cnt V * (colsF m V).card → cnt V * (colsF m V).card ≤ hi → Q V := by
  intro V hcl hF hlo hhi
  apply hs hwf ∅ ?_ (by simp [cnt]) V hcl hF (Finset.empty_subset _) ?_ hlo hhi
  · refine ⟨?_, ?_, by simp, by simp⟩
    · rw [hE0]; apply EX_congr
      intro j
      exact ⟨fun _ i hi => absurd hi (by simp), fun _ => trivial⟩
    · simp [pk_zero]
  · intro v _
    have : v ∈ rowsF D := by simpa [rowsF] using hcov v
    simpa using this

end AG25W

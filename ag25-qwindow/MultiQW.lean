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

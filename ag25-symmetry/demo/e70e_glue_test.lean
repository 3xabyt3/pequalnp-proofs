import Mathlib

/-!
# AG25 symmetry transport (self-contained, Mathlib only)

Table: `zz M i j` = bit `j` of `M[i]` is 0 (the hub statements' `z`/`Z`, definitionally).
An automorphism `a : Aut M` is a pair of permutations (rows `a.s`, columns `a.t`) with
`zz M (a.s i) (a.t j) ↔ zz M i j`.  `Aut.ofLists M s si t ti h` builds one from explicit lists
(images and inverse images), `h : okAut M s si t ti = true` is checked by `decide`
(750 testBits + 110 index checks per map).

Transport lemmas: `cols_act`, `rows_act`, `zcols_act`, `closed_act`, `rect_act`, `hit_act`,
`sum_rect_act`, `card_act`, `mem_act`, `maskCells_act`, and the family lemmas `fam_closed_act`,
`fam_cover_act` (covers by closed rectangles). `reduce`: a case list follows from the
representatives plus one map index per case.
-/

namespace AG25Sym
open Finset

abbrev zz (M : List ℕ) (i : Fin 25) (j : Fin 30) : Prop := (M.getD i.val 0).testBit j.val = false

def pr (l : List ℕ) (i : Fin 25) : Fin 25 := ⟨l.getD i.val 0 % 25, Nat.mod_lt _ (by decide)⟩
def pc (l : List ℕ) (j : Fin 30) : Fin 30 := ⟨l.getD j.val 0 % 30, Nat.mod_lt _ (by decide)⟩

/-- Bool check that (s, t) is a table automorphism with inverses (si, ti). -/
def okAut (M s si t ti : List ℕ) : Bool :=
  (List.finRange 25).all (fun i => pr si (pr s i) == i && pr s (pr si i) == i) &&
  ((List.finRange 30).all (fun j => pc ti (pc t j) == j && pc t (pc ti j) == j) &&
  (List.finRange 25).all (fun i => (List.finRange 30).all (fun j =>
     (M.getD (pr s i).val 0).testBit (pc t j).val == (M.getD i.val 0).testBit j.val)))

structure Aut (M : List ℕ) where
  s : Equiv.Perm (Fin 25)
  t : Equiv.Perm (Fin 30)
  hz : ∀ i j, zz M (s i) (t j) ↔ zz M i j

theorem okAut_spec {M s si t ti : List ℕ} (h : okAut M s si t ti = true) :
    (∀ i, pr si (pr s i) = i) ∧ (∀ i, pr s (pr si i) = i) ∧ (∀ j, pc ti (pc t j) = j) ∧
    (∀ j, pc t (pc ti j) = j) ∧ (∀ i j, zz M (pr s i) (pc t j) ↔ zz M i j) := by
  simp only [okAut, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i => (h1 i).1, fun i => (h1 i).2, fun j => (h2 j).1, fun j => (h2 j).2,
    fun i j => ?_⟩
  simp only [zz]
  rw [h3 i j]

def Aut.ofLists (M s si t ti : List ℕ) (h : okAut M s si t ti = true) : Aut M where
  s := ⟨pr s, pr si, (okAut_spec h).1, (okAut_spec h).2.1⟩
  t := ⟨pc t, pc ti, (okAut_spec h).2.2.1, (okAut_spec h).2.2.2.1⟩
  hz := (okAut_spec h).2.2.2.2

variable {M : List ℕ}

def Aut.id (M : List ℕ) : Aut M := ⟨Equiv.refl _, Equiv.refl _, fun _ _ => Iff.rfl⟩

/-- first `a`, then `b` -/
def Aut.trans (a b : Aut M) : Aut M :=
  ⟨a.s.trans b.s, a.t.trans b.t, fun i j => by
    simp only [Equiv.trans_apply]; rw [b.hz, a.hz]⟩

def Aut.symm (a : Aut M) : Aut M :=
  ⟨a.s.symm, a.t.symm, fun i j => by
    have := a.hz (a.s.symm i) (a.t.symm j)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm⟩

/-- action on row sets, column sets, cells -/
def actR (a : Aut M) (A : Finset (Fin 25)) : Finset (Fin 25) := A.map a.s.toEmbedding
def actC (a : Aut M) (B : Finset (Fin 30)) : Finset (Fin 30) := B.map a.t.toEmbedding
def cellE (a : Aut M) : Fin 25 × Fin 30 ≃ Fin 25 × Fin 30 := a.s.prodCongr a.t

def cols (M : List ℕ) (A : Finset (Fin 25)) : Finset (Fin 30) :=
  univ.filter fun j => ∀ i ∈ A, zz M i j
def rows (M : List ℕ) (B : Finset (Fin 30)) : Finset (Fin 25) :=
  univ.filter fun i => ∀ j ∈ B, zz M i j
def closed (M : List ℕ) (A : Finset (Fin 25)) : Prop :=
  ∀ i, (∀ j ∈ cols M A, zz M i j) → i ∈ A
def rect (M : List ℕ) (A : Finset (Fin 25)) : Finset (Fin 25 × Fin 30) := A ×ˢ cols M A
def hit (M : List ℕ) (A : Finset (Fin 25)) (i : Fin 25) (j : Fin 30) : Prop :=
  i ∈ A ∧ j ∈ cols M A

theorem mem_act (a : Aut M) (A : Finset (Fin 25)) (i : Fin 25) : a.s i ∈ actR a A ↔ i ∈ A := by
  simp [actR]

theorem mem_actC (a : Aut M) (B : Finset (Fin 30)) (j : Fin 30) : a.t j ∈ actC a B ↔ j ∈ B := by
  simp [actC]

theorem card_act (a : Aut M) (A : Finset (Fin 25)) : (actR a A).card = A.card := by
  simp [actR]

theorem cols_act (a : Aut M) (A : Finset (Fin 25)) : cols M (actR a A) = actC a (cols M A) := by
  ext j
  simp only [cols, actR, actC, mem_filter, mem_univ, true_and, Finset.mem_map_equiv]
  constructor
  · intro h x hx
    have := h (a.s x) (by simpa using hx)
    rw [← a.hz x (a.t.symm j)]
    simpa using this
  · intro h x hx
    have h2 := a.hz (a.s.symm x) (a.t.symm j)
    simp only [Equiv.apply_symm_apply] at h2
    exact h2.2 (h _ hx)

theorem rows_act (a : Aut M) (B : Finset (Fin 30)) : rows M (actC a B) = actR a (rows M B) := by
  ext i
  simp only [rows, actR, actC, mem_filter, mem_univ, true_and, Finset.mem_map_equiv]
  constructor
  · intro h x hx
    have := h (a.t x) (by simpa using hx)
    rw [← a.hz (a.s.symm i) x]
    simpa using this
  · intro h x hx
    have h2 := a.hz (a.s.symm i) (a.t.symm x)
    simp only [Equiv.apply_symm_apply] at h2
    exact h2.2 (h _ hx)

theorem zcols_act (a : Aut M) (A : Finset (Fin 25)) (i : Fin 25) :
    (∀ j ∈ cols M (actR a A), zz M (a.s i) j) ↔ ∀ j ∈ cols M A, zz M i j := by
  rw [cols_act]
  simp only [actC, Finset.forall_mem_map, Equiv.coe_toEmbedding]
  exact forall_congr' fun j => imp_congr_right fun _ => a.hz i j

theorem closed_act (a : Aut M) (A : Finset (Fin 25)) : closed M (actR a A) ↔ closed M A := by
  constructor
  · intro h i hi
    exact (mem_act a A i).1 (h (a.s i) ((zcols_act a A i).2 hi))
  · intro h i hi
    have h2 := (zcols_act a A (a.s.symm i)).1 (by simpa using hi)
    have := (mem_act a A (a.s.symm i)).2 (h _ h2)
    simpa using this

theorem rect_act (a : Aut M) (A : Finset (Fin 25)) :
    rect M (actR a A) = (rect M A).map (cellE a).toEmbedding := by
  rw [rect, rect, cols_act]
  ext ⟨i, j⟩
  simp only [Finset.mem_map_equiv, mem_product, actR, actC, cellE,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map]

theorem sum_rect_act {β} [AddCommMonoid β] (a : Aut M) (A : Finset (Fin 25))
    (f : Fin 25 × Fin 30 → β) : ∑ x ∈ rect M (actR a A), f x = ∑ x ∈ rect M A, f (cellE a x) := by
  rw [rect_act, Finset.sum_map]; rfl

theorem hit_act (a : Aut M) (A : Finset (Fin 25)) (i : Fin 25) (j : Fin 30) :
    hit M (actR a A) (a.s i) (a.t j) ↔ hit M A i j := by
  simp only [hit, cols_act, mem_act, mem_actC]

theorem cols_nonempty_act (a : Aut M) (A : Finset (Fin 25)) :
    (cols M (actR a A)).Nonempty ↔ (cols M A).Nonempty := by
  rw [cols_act]; simp [actC]

theorem nonempty_act (a : Aut M) (A : Finset (Fin 25)) : (actR a A).Nonempty ↔ A.Nonempty := by
  simp [actR]

/-- cell sets given by a bitmask list `N` (bit j of N[i]); invariance is a `decide` per map -/
def maskCells (N : List ℕ) : Finset (Fin 25 × Fin 30) :=
  univ.filter fun x => (N.getD x.1.val 0).testBit x.2.val = true

theorem maskCells_act (N : List ℕ) (a : Aut M)
    (h : ∀ i j, (N.getD (a.s i).val 0).testBit (a.t j).val = (N.getD i.val 0).testBit j.val) :
    (maskCells N).map (cellE a).toEmbedding = maskCells N := by
  ext ⟨i, j⟩
  simp only [maskCells, Finset.mem_map_equiv, mem_filter, mem_univ, true_and, cellE,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map]
  have := h (a.s.symm i) (a.t.symm j)
  simp only [Equiv.apply_symm_apply] at this
  rw [this]

/-! ## families of rectangles (covers) -/

theorem fam_closed_act {n : ℕ} (a : Aut M) (R : Fin n → Finset (Fin 25))
    (h : ∀ k, (R k).Nonempty ∧ (cols M (R k)).Nonempty ∧ closed M (R k)) :
    ∀ k, (actR a (R k)).Nonempty ∧ (cols M (actR a (R k))).Nonempty ∧ closed M (actR a (R k)) :=
  fun k => ⟨(nonempty_act a _).2 (h k).1, (cols_nonempty_act a _).2 (h k).2.1,
    (closed_act a _).2 (h k).2.2⟩

theorem fam_cover_act {n : ℕ} (a : Aut M) (R : Fin n → Finset (Fin 25))
    (h : ∀ i j, zz M i j → ∃ k, i ∈ R k ∧ j ∈ cols M (R k)) :
    ∀ i j, zz M i j → ∃ k, i ∈ actR a (R k) ∧ j ∈ cols M (actR a (R k)) := by
  intro i j hz
  have hz' : zz M (a.s.symm i) (a.t.symm j) := by
    have := a.hz (a.s.symm i) (a.t.symm j)
    simp only [Equiv.apply_symm_apply] at this
    exact this.1 hz
  obtain ⟨k, hk1, hk2⟩ := h _ _ hz'
  refine ⟨k, ?_, ?_⟩
  · have := (mem_act a (R k) (a.s.symm i)).2 hk1
    simpa using this
  · rw [cols_act]
    have := (mem_actC a (cols M (R k)) (a.t.symm j)).2 hk2
    simpa using this

/-- line-incidence counts: `(A.filter (¬ zz M · j)).card` is preserved with `j ↦ a.t j` -/
theorem card_filter_act (a : Aut M) (A : Finset (Fin 25)) (j : Fin 30) :
    ((actR a A).filter fun i => ¬ zz M i (a.t j)).card = (A.filter fun i => ¬ zz M i j).card := by
  simp only [actR, Finset.filter_map, Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [Function.comp, Equiv.coe_toEmbedding]
  rw [a.hz]

/-! ## price / cost certificates -/

theorem sum_sdiff_rect_act {β} [AddCommMonoid β] (a : Aut M) (E : Finset (Fin 25 × Fin 30))
    (hE : E.map (cellE a).toEmbedding = E) (A : Finset (Fin 25)) (f : Fin 25 × Fin 30 → β) :
    ∑ x ∈ E \ rect M A, f (cellE a x) = ∑ x ∈ E \ rect M (actR a A), f x := by
  conv_rhs => rw [rect_act, ← hE, ← Finset.map_sdiff, Finset.sum_map]
  rfl

theorem load_act {β} [AddCommMonoid β] [PartialOrder β] (a : Aut M) (f : Fin 25 × Fin 30 → β)
    (c : β) (h : ∀ T, ∑ x ∈ rect M T, f x ≤ c) : ∀ T, ∑ x ∈ rect M T, f (cellE a x) ≤ c := by
  intro T
  rw [← sum_rect_act]
  exact h _

/-- transport for the '∃ cost' shape (f16d / e70e family): a cost for `actR a A` gives one for `A`
(cost ∘ cellE a), when `a` preserves the cell set `maskCells N` and the zero cell `(i0, j0)`. -/
theorem cost_inv (a : Aut M) (N : List ℕ) (i0 : Fin 25) (j0 : Fin 30)
    (hE : (maskCells N).map (cellE a).toEmbedding = maskCells N) (h0 : a.s i0 = i0 ∧ a.t j0 = j0)
    (lo cap : ℕ) (A : Finset (Fin 25)) :
    (∃ cost : Fin 25 × Fin 30 → ℕ, cost (i0, j0) = 0 ∧
      lo < ∑ x ∈ maskCells N \ rect M (actR a A), cost x ∧ ∀ T, ∑ x ∈ rect M T, cost x ≤ cap) →
    (∃ cost : Fin 25 × Fin 30 → ℕ, cost (i0, j0) = 0 ∧
      lo < ∑ x ∈ maskCells N \ rect M A, cost x ∧ ∀ T, ∑ x ∈ rect M T, cost x ≤ cap) := by
  rintro ⟨cost, hc0, hlo, hcap⟩
  refine ⟨fun x => cost (cellE a x), ?_, ?_, load_act a cost cap hcap⟩
  · simp only [cellE, Equiv.prodCongr_apply, Prod.map, h0.1, h0.2]; exact hc0
  · rw [sum_sdiff_rect_act a _ hE]; exact hlo

/-! ## case lists -/

/-- `∀ c ∈ cases, P c` from the representatives: each case `w.1` comes with a map index `w.2`
such that `act w.2 w.1 ∈ reps`; `hinv` is the statement-specific transport. -/
theorem reduce {α : Type} [DecidableEq α] (P : α → Prop) (act : ℕ → α → α)
    (hinv : ∀ k c, P (act k c) → P c) (wit : List (α × ℕ)) (reps : List α)
    (hw : wit.all (fun w => decide (act w.2 w.1 ∈ reps)) = true) (hr : ∀ c ∈ reps, P c) :
    ∀ w ∈ wit, P w.1 := by
  intro w hw'
  have := List.all_eq_true.1 hw w hw'
  exact hinv w.2 w.1 (hr _ (of_decide_eq_true this))



def MT : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def REQ : List ℕ := [744974922,743892521,1035857787,354982048,1022868975,710265962,708030025,997718971,313274656,1005514479,934803198,931098109,922673115,543229472,937163631,796835710,788396797,803993083,0,801071023,519827390,535289725,534724347,137511008,528349135]
/-- glue test: the e70e statement's own let-definitions unify with Sym.lean's (cost shape) -/
theorem e70e_inv (a : Aut MT) (hE : (maskCells REQ).map (cellE a).toEmbedding = maskCells REQ)
    (h0 : a.s 4 = 4 ∧ a.t 2 = 2) :
    let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
    let Z := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
    let required : List ℕ := [744974922,743892521,1035857787,354982048,1022868975,710265962,708030025,997718971,313274656,1005514479,934803198,931098109,922673115,543229472,937163631,796835710,788396797,803993083,0,801071023,519827390,535289725,534724347,137511008,528349135]
    let E := (Finset.univ : Finset (Fin 25 × Fin 30)).filter (fun x => (required.getD x.1.val 0).testBit x.2.val = true)
    let cols := fun A : Finset (Fin 25) => (Finset.univ : Finset (Fin 30)).filter (fun j => ∀ i ∈ A, Z i j)
    let rect := fun A => Finset.product A (cols A)
    ∀ A : Finset (Fin 25),
    (∃ cost : Fin 25 × Fin 30 → ℕ, (cost (4, 2) = 0) ∧ 10230 < (∑ x ∈ E \ rect (actR a A), cost x) ∧ ∀ T : Finset (Fin 25), (∑ x ∈ rect T, cost x) ≤ 1023) →
    (∃ cost : Fin 25 × Fin 30 → ℕ, (cost (4, 2) = 0) ∧ 10230 < (∑ x ∈ E \ rect A, cost x) ∧ ∀ T : Finset (Fin 25), (∑ x ∈ rect T, cost x) ≤ 1023) := by
  intro M Z required E cols rect A
  exact cost_inv a REQ 4 2 hE h0 10230 1023 A

/-- the mask invariance hypothesis from a decidable per-map check -/
example (a : Aut MT) (h : ∀ i j, (REQ.getD (a.s i).val 0).testBit (a.t j).val = (REQ.getD i.val 0).testBit j.val) :
    (maskCells REQ).map (cellE a).toEmbedding = maskCells REQ := maskCells_act REQ a h
end AG25Sym

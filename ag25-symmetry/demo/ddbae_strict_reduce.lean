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

end AG25Sym

def AG25Sym.MT : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

namespace AG25Sym.DDB
open AG25Sym

def gA0 : Aut MT := Aut.ofLists MT [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide +kernel)
def gA1 : Aut MT := Aut.ofLists MT [0,1,2,3,4,9,5,6,7,8,13,14,10,11,12,17,18,19,15,16,21,22,23,24,20] [0,1,2,3,4,6,7,8,9,5,12,13,14,10,11,18,19,15,16,17,24,20,21,22,23] [20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,25,26,27,28,29] [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,25,26,27,28,29] (by decide +kernel)
def gA2 : Aut MT := Aut.ofLists MT [0,1,2,3,4,8,9,5,6,7,11,12,13,14,10,19,15,16,17,18,22,23,24,20,21] [0,1,2,3,4,7,8,9,5,6,14,10,11,12,13,16,17,18,19,15,23,24,20,21,22] [15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,25,26,27,28,29] [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,25,26,27,28,29] (by decide +kernel)
def gA3 : Aut MT := Aut.ofLists MT [0,1,2,3,4,7,8,9,5,6,14,10,11,12,13,16,17,18,19,15,23,24,20,21,22] [0,1,2,3,4,8,9,5,6,7,11,12,13,14,10,19,15,16,17,18,22,23,24,20,21] [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,25,26,27,28,29] [15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,25,26,27,28,29] (by decide +kernel)
def gA4 : Aut MT := Aut.ofLists MT [0,1,2,3,4,6,7,8,9,5,12,13,14,10,11,18,19,15,16,17,24,20,21,22,23] [0,1,2,3,4,9,5,6,7,8,13,14,10,11,12,17,18,19,15,16,21,22,23,24,20] [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4,25,26,27,28,29] [20,21,22,23,24,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,25,26,27,28,29] (by decide +kernel)
def gA5 : Aut MT := Aut.ofLists MT [0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14] [0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19] [0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19,25,28,26,29,27] [0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,25,27,29,26,28] (by decide +kernel)
def gA6 : Aut MT := Aut.ofLists MT [0,1,2,3,4,17,18,19,15,16,9,5,6,7,8,21,22,23,24,20,13,14,10,11,12] [0,1,2,3,4,11,12,13,14,10,22,23,24,20,21,8,9,5,6,7,19,15,16,17,18] [20,21,22,23,24,5,6,7,8,9,15,16,17,18,19,0,1,2,3,4,10,11,12,13,14,25,28,26,29,27] [15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,0,1,2,3,4,25,27,29,26,28] (by decide +kernel)
def gA7 : Aut MT := Aut.ofLists MT [0,1,2,3,4,19,15,16,17,18,8,9,5,6,7,22,23,24,20,21,11,12,13,14,10] [0,1,2,3,4,12,13,14,10,11,24,20,21,22,23,6,7,8,9,5,18,19,15,16,17] [15,16,17,18,19,0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,25,28,26,29,27] [5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,25,27,29,26,28] (by decide +kernel)
def gA8 : Aut MT := Aut.ofLists MT [0,1,2,3,4,16,17,18,19,15,7,8,9,5,6,23,24,20,21,22,14,10,11,12,13] [0,1,2,3,4,13,14,10,11,12,21,22,23,24,20,9,5,6,7,8,17,18,19,15,16] [10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19,0,1,2,3,4,25,28,26,29,27] [20,21,22,23,24,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,25,27,29,26,28] (by decide +kernel)
def gA9 : Aut MT := Aut.ofLists MT [0,1,2,3,4,18,19,15,16,17,6,7,8,9,5,24,20,21,22,23,12,13,14,10,11] [0,1,2,3,4,14,10,11,12,13,23,24,20,21,22,7,8,9,5,6,16,17,18,19,15] [5,6,7,8,9,15,16,17,18,19,0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,25,28,26,29,27] [10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,25,27,29,26,28] (by decide +kernel)
def gA10 : Aut MT := Aut.ofLists MT [0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19] [0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14] [0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,25,27,29,26,28] [0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19,25,28,26,29,27] (by decide +kernel)
def gA11 : Aut MT := Aut.ofLists MT [0,1,2,3,4,14,10,11,12,13,23,24,20,21,22,7,8,9,5,6,16,17,18,19,15] [0,1,2,3,4,18,19,15,16,17,6,7,8,9,5,24,20,21,22,23,12,13,14,10,11] [10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,25,27,29,26,28] [5,6,7,8,9,15,16,17,18,19,0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,25,28,26,29,27] (by decide +kernel)
def gA12 : Aut MT := Aut.ofLists MT [0,1,2,3,4,13,14,10,11,12,21,22,23,24,20,9,5,6,7,8,17,18,19,15,16] [0,1,2,3,4,16,17,18,19,15,7,8,9,5,6,23,24,20,21,22,14,10,11,12,13] [20,21,22,23,24,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,25,27,29,26,28] [10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19,0,1,2,3,4,25,28,26,29,27] (by decide +kernel)
def gA13 : Aut MT := Aut.ofLists MT [0,1,2,3,4,12,13,14,10,11,24,20,21,22,23,6,7,8,9,5,18,19,15,16,17] [0,1,2,3,4,19,15,16,17,18,8,9,5,6,7,22,23,24,20,21,11,12,13,14,10] [5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,0,1,2,3,4,15,16,17,18,19,25,27,29,26,28] [15,16,17,18,19,0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,25,28,26,29,27] (by decide +kernel)
def gA14 : Aut MT := Aut.ofLists MT [0,1,2,3,4,11,12,13,14,10,22,23,24,20,21,8,9,5,6,7,19,15,16,17,18] [0,1,2,3,4,17,18,19,15,16,9,5,6,7,8,21,22,23,24,20,13,14,10,11,12] [15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,0,1,2,3,4,25,27,29,26,28] [20,21,22,23,24,5,6,7,8,9,15,16,17,18,19,0,1,2,3,4,10,11,12,13,14,25,28,26,29,27] (by decide +kernel)
def gA15 : Aut MT := Aut.ofLists MT [0,1,2,3,4,22,23,24,20,21,19,15,16,17,18,11,12,13,14,10,8,9,5,6,7] [0,1,2,3,4,22,23,24,20,21,19,15,16,17,18,11,12,13,14,10,8,9,5,6,7] [15,16,17,18,19,10,11,12,13,14,5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,25,29,28,27,26] [15,16,17,18,19,10,11,12,13,14,5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,25,29,28,27,26] (by decide +kernel)
def gA16 : Aut MT := Aut.ofLists MT [0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,5,6,7,8,9] [0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,5,6,7,8,9] [0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,5,6,7,8,9,25,29,28,27,26] [0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,5,6,7,8,9,25,29,28,27,26] (by decide +kernel)
def gA17 : Aut MT := Aut.ofLists MT [0,1,2,3,4,23,24,20,21,22,16,17,18,19,15,14,10,11,12,13,7,8,9,5,6] [0,1,2,3,4,23,24,20,21,22,16,17,18,19,15,14,10,11,12,13,7,8,9,5,6] [10,11,12,13,14,5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,25,29,28,27,26] [10,11,12,13,14,5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,25,29,28,27,26] (by decide +kernel)
def gA18 : Aut MT := Aut.ofLists MT [0,1,2,3,4,24,20,21,22,23,18,19,15,16,17,12,13,14,10,11,6,7,8,9,5] [0,1,2,3,4,24,20,21,22,23,18,19,15,16,17,12,13,14,10,11,6,7,8,9,5] [5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,25,29,28,27,26] [5,6,7,8,9,0,1,2,3,4,20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,25,29,28,27,26] (by decide +kernel)
def gA19 : Aut MT := Aut.ofLists MT [0,1,2,3,4,21,22,23,24,20,17,18,19,15,16,13,14,10,11,12,9,5,6,7,8] [0,1,2,3,4,21,22,23,24,20,17,18,19,15,16,13,14,10,11,12,9,5,6,7,8] [20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,5,6,7,8,9,0,1,2,3,4,25,29,28,27,26] [20,21,22,23,24,15,16,17,18,19,10,11,12,13,14,5,6,7,8,9,0,1,2,3,4,25,29,28,27,26] (by decide +kernel)

def MAPS : List (Aut MT) := [gA0, gA1, gA2, gA3, gA4, gA5, gA6, gA7, gA8, gA9, gA10, gA11, gA12, gA13, gA14, gA15, gA16, gA17, gA18, gA19]
def gl (k : ℕ) : Aut MT := MAPS.getD k (Aut.id MT)

/-- the pinned data a map must preserve -/
abbrev Pres (a : Aut MT) : Prop := (a.s 0 = 0) ∧ (a.s 1 = 1)

theorem pres_fin : ∀ k : Fin 20, Pres (gl k) := by decide +kernel

theorem actR_id (c : Finset (Fin 25)) : actR (Aut.id MT) c = c := by
  simp [actR, Aut.id]

theorem gl_out (k : ℕ) (hk : 20 ≤ k) : gl k = Aut.id MT := by
  have : MAPS.length ≤ k := by simp only [MAPS, List.length_cons, List.length_nil]; omega
  unfold gl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this]; rfl

def REPS : List (Finset (Fin 25)) := [({1, 2, 5} : Finset (Fin 25)), ({1, 3, 5} : Finset (Fin 25)), ({1, 4, 5} : Finset (Fin 25)), ({1, 5, 6} : Finset (Fin 25)), ({1, 5, 7} : Finset (Fin 25)), ({1, 5, 10} : Finset (Fin 25)), ({1, 6, 10} : Finset (Fin 25)), ({1, 7, 10} : Finset (Fin 25)), ({1, 9, 10} : Finset (Fin 25)), ({1, 5, 20} : Finset (Fin 25)), ({1, 8, 20} : Finset (Fin 25)), ({1, 11, 15} : Finset (Fin 25)), ({1, 9, 20} : Finset (Fin 25))]

def WIT : List (Finset (Fin 25) × ℕ) := [(({1, 2, 5} : Finset (Fin 25)), 0), (({1, 3, 5} : Finset (Fin 25)), 0), (({1, 4, 5} : Finset (Fin 25)), 0), (({1, 2, 6} : Finset (Fin 25)), 1), (({1, 3, 6} : Finset (Fin 25)), 1), (({1, 4, 6} : Finset (Fin 25)), 1), (({1, 5, 6} : Finset (Fin 25)), 0), (({1, 2, 7} : Finset (Fin 25)), 2), (({1, 3, 7} : Finset (Fin 25)), 2), (({1, 4, 7} : Finset (Fin 25)), 2), (({1, 5, 7} : Finset (Fin 25)), 0), (({1, 6, 7} : Finset (Fin 25)), 1), (({1, 2, 8} : Finset (Fin 25)), 3), (({1, 3, 8} : Finset (Fin 25)), 3), (({1, 4, 8} : Finset (Fin 25)), 3), (({1, 5, 8} : Finset (Fin 25)), 3), (({1, 6, 8} : Finset (Fin 25)), 1), (({1, 7, 8} : Finset (Fin 25)), 2), (({1, 2, 9} : Finset (Fin 25)), 4), (({1, 3, 9} : Finset (Fin 25)), 4), (({1, 4, 9} : Finset (Fin 25)), 4), (({1, 5, 9} : Finset (Fin 25)), 4), (({1, 6, 9} : Finset (Fin 25)), 4), (({1, 7, 9} : Finset (Fin 25)), 2), (({1, 8, 9} : Finset (Fin 25)), 3), (({1, 2, 10} : Finset (Fin 25)), 5), (({1, 3, 10} : Finset (Fin 25)), 5), (({1, 4, 10} : Finset (Fin 25)), 5), (({1, 5, 10} : Finset (Fin 25)), 0), (({1, 6, 10} : Finset (Fin 25)), 0), (({1, 7, 10} : Finset (Fin 25)), 0), (({1, 9, 10} : Finset (Fin 25)), 0), (({1, 2, 11} : Finset (Fin 25)), 6), (({1, 3, 11} : Finset (Fin 25)), 6), (({1, 4, 11} : Finset (Fin 25)), 6), (({1, 5, 11} : Finset (Fin 25)), 3), (({1, 7, 11} : Finset (Fin 25)), 3), (({1, 8, 11} : Finset (Fin 25)), 3), (({1, 9, 11} : Finset (Fin 25)), 3), (({1, 10, 11} : Finset (Fin 25)), 5), (({1, 2, 12} : Finset (Fin 25)), 7), (({1, 3, 12} : Finset (Fin 25)), 7), (({1, 4, 12} : Finset (Fin 25)), 7), (({1, 5, 12} : Finset (Fin 25)), 1), (({1, 6, 12} : Finset (Fin 25)), 1), (({1, 7, 12} : Finset (Fin 25)), 1), (({1, 8, 12} : Finset (Fin 25)), 1), (({1, 10, 12} : Finset (Fin 25)), 5), (({1, 11, 12} : Finset (Fin 25)), 6), (({1, 2, 13} : Finset (Fin 25)), 8), (({1, 3, 13} : Finset (Fin 25)), 8), (({1, 4, 13} : Finset (Fin 25)), 8), (({1, 5, 13} : Finset (Fin 25)), 4), (({1, 6, 13} : Finset (Fin 25)), 4), (({1, 8, 13} : Finset (Fin 25)), 4), (({1, 9, 13} : Finset (Fin 25)), 4), (({1, 10, 13} : Finset (Fin 25)), 8), (({1, 11, 13} : Finset (Fin 25)), 6), (({1, 12, 13} : Finset (Fin 25)), 7), (({1, 2, 14} : Finset (Fin 25)), 9), (({1, 3, 14} : Finset (Fin 25)), 9), (({1, 4, 14} : Finset (Fin 25)), 9), (({1, 6, 14} : Finset (Fin 25)), 2), (({1, 7, 14} : Finset (Fin 25)), 2), (({1, 8, 14} : Finset (Fin 25)), 2), (({1, 9, 14} : Finset (Fin 25)), 2), (({1, 10, 14} : Finset (Fin 25)), 9), (({1, 11, 14} : Finset (Fin 25)), 9), (({1, 12, 14} : Finset (Fin 25)), 7), (({1, 5, 15} : Finset (Fin 25)), 10), (({1, 6, 15} : Finset (Fin 25)), 11), (({1, 7, 15} : Finset (Fin 25)), 12), (({1, 5, 20} : Finset (Fin 25)), 0), (({1, 8, 15} : Finset (Fin 25)), 13), (({1, 10, 15} : Finset (Fin 25)), 5), (({1, 8, 20} : Finset (Fin 25)), 0), (({1, 11, 15} : Finset (Fin 25)), 0), (({1, 9, 20} : Finset (Fin 25)), 0), (({1, 10, 20} : Finset (Fin 25)), 5), (({1, 13, 15} : Finset (Fin 25)), 5), (({1, 11, 20} : Finset (Fin 25)), 5), (({1, 12, 20} : Finset (Fin 25)), 5), (({1, 5, 16} : Finset (Fin 25)), 10), (({1, 7, 16} : Finset (Fin 25)), 12), (({1, 9, 16} : Finset (Fin 25)), 14), (({1, 7, 21} : Finset (Fin 25)), 4), (({1, 8, 21} : Finset (Fin 25)), 4), (({1, 9, 21} : Finset (Fin 25)), 4), (({1, 12, 16} : Finset (Fin 25)), 9), (({1, 10, 21} : Finset (Fin 25)), 8), (({1, 12, 21} : Finset (Fin 25)), 8), (({1, 13, 21} : Finset (Fin 25)), 8), (({1, 14, 20} : Finset (Fin 25)), 5), (({1, 13, 14} : Finset (Fin 25)), 8), (({1, 5, 17} : Finset (Fin 25)), 10), (({1, 9, 22} : Finset (Fin 25)), 8), (({1, 12, 17} : Finset (Fin 25)), 8), (({1, 10, 22} : Finset (Fin 25)), 6), (({1, 11, 22} : Finset (Fin 25)), 6), (({1, 22, 24} : Finset (Fin 25)), 15), (({1, 12, 22} : Finset (Fin 25)), 6), (({1, 2, 15} : Finset (Fin 25)), 10), (({1, 3, 15} : Finset (Fin 25)), 10), (({1, 4, 15} : Finset (Fin 25)), 10), (({1, 2, 20} : Finset (Fin 25)), 16), (({1, 3, 20} : Finset (Fin 25)), 16), (({1, 4, 20} : Finset (Fin 25)), 16), (({1, 6, 20} : Finset (Fin 25)), 7), (({1, 13, 22} : Finset (Fin 25)), 6), (({1, 16, 22} : Finset (Fin 25)), 17), (({1, 19, 22} : Finset (Fin 25)), 15), (({1, 15, 21} : Finset (Fin 25)), 16), (({1, 14, 15} : Finset (Fin 25)), 5), (({1, 18, 23} : Finset (Fin 25)), 18), (({1, 8, 23} : Finset (Fin 25)), 6), (({1, 10, 23} : Finset (Fin 25)), 9), (({1, 3, 18} : Finset (Fin 25)), 11), (({1, 4, 18} : Finset (Fin 25)), 11), (({1, 2, 23} : Finset (Fin 25)), 17), (({1, 6, 18} : Finset (Fin 25)), 11), (({1, 4, 23} : Finset (Fin 25)), 17), (({1, 7, 18} : Finset (Fin 25)), 12), (({1, 5, 23} : Finset (Fin 25)), 2), (({1, 8, 18} : Finset (Fin 25)), 13), (({1, 6, 23} : Finset (Fin 25)), 2), (({1, 11, 23} : Finset (Fin 25)), 9), (({1, 9, 18} : Finset (Fin 25)), 14), (({1, 7, 23} : Finset (Fin 25)), 2), (({1, 10, 18} : Finset (Fin 25)), 7), (({1, 11, 18} : Finset (Fin 25)), 7), (({1, 12, 18} : Finset (Fin 25)), 7), (({1, 13, 23} : Finset (Fin 25)), 9), (({1, 2, 18} : Finset (Fin 25)), 11), (({1, 3, 23} : Finset (Fin 25)), 17), (({1, 13, 18} : Finset (Fin 25)), 1), (({1, 16, 18} : Finset (Fin 25)), 12), (({1, 3, 16} : Finset (Fin 25)), 12), (({1, 4, 16} : Finset (Fin 25)), 12), (({1, 2, 21} : Finset (Fin 25)), 19), (({1, 4, 21} : Finset (Fin 25)), 19), (({1, 5, 21} : Finset (Fin 25)), 5), (({1, 8, 16} : Finset (Fin 25)), 13), (({1, 10, 16} : Finset (Fin 25)), 2), (({1, 14, 23} : Finset (Fin 25)), 9), (({1, 13, 16} : Finset (Fin 25)), 9), (({1, 14, 16} : Finset (Fin 25)), 9), (({1, 15, 18} : Finset (Fin 25)), 11), (({1, 20, 23} : Finset (Fin 25)), 17), (({1, 15, 22} : Finset (Fin 25)), 16), (({1, 18, 20} : Finset (Fin 25)), 18), (({1, 17, 21} : Finset (Fin 25)), 19), (({1, 15, 16} : Finset (Fin 25)), 10), (({1, 20, 21} : Finset (Fin 25)), 16), (({1, 19, 24} : Finset (Fin 25)), 15), (({1, 3, 19} : Finset (Fin 25)), 13), (({1, 4, 19} : Finset (Fin 25)), 13), (({1, 5, 19} : Finset (Fin 25)), 10), (({1, 6, 19} : Finset (Fin 25)), 11), (({1, 4, 24} : Finset (Fin 25)), 18), (({1, 5, 24} : Finset (Fin 25)), 1), (({1, 8, 19} : Finset (Fin 25)), 13), (({1, 9, 19} : Finset (Fin 25)), 14), (({1, 7, 24} : Finset (Fin 25)), 9), (({1, 10, 19} : Finset (Fin 25)), 6), (({1, 11, 19} : Finset (Fin 25)), 6), (({1, 9, 24} : Finset (Fin 25)), 1), (({1, 12, 19} : Finset (Fin 25)), 3), (({1, 11, 24} : Finset (Fin 25)), 7), (({1, 2, 19} : Finset (Fin 25)), 13), (({1, 2, 24} : Finset (Fin 25)), 18), (({1, 3, 24} : Finset (Fin 25)), 18), (({1, 6, 24} : Finset (Fin 25)), 1), (({1, 12, 24} : Finset (Fin 25)), 7), (({1, 13, 24} : Finset (Fin 25)), 7), (({1, 21, 23} : Finset (Fin 25)), 19), (({1, 2, 16} : Finset (Fin 25)), 12), (({1, 3, 21} : Finset (Fin 25)), 19), (({1, 19, 21} : Finset (Fin 25)), 15), (({1, 14, 24} : Finset (Fin 25)), 7), (({1, 14, 19} : Finset (Fin 25)), 6), (({1, 18, 21} : Finset (Fin 25)), 18), (({1, 2, 17} : Finset (Fin 25)), 14), (({1, 3, 17} : Finset (Fin 25)), 14), (({1, 4, 17} : Finset (Fin 25)), 14), (({1, 2, 22} : Finset (Fin 25)), 15), (({1, 3, 22} : Finset (Fin 25)), 15), (({1, 6, 17} : Finset (Fin 25)), 11), (({1, 4, 22} : Finset (Fin 25)), 15), (({1, 7, 17} : Finset (Fin 25)), 12), (({1, 6, 22} : Finset (Fin 25)), 3), (({1, 9, 17} : Finset (Fin 25)), 14), (({1, 7, 22} : Finset (Fin 25)), 3), (({1, 8, 22} : Finset (Fin 25)), 3), (({1, 11, 17} : Finset (Fin 25)), 8), (({1, 15, 24} : Finset (Fin 25)), 16), (({1, 17, 20} : Finset (Fin 25)), 19), (({1, 13, 17} : Finset (Fin 25)), 8), (({1, 15, 19} : Finset (Fin 25)), 13), (({1, 20, 24} : Finset (Fin 25)), 18), (({1, 14, 17} : Finset (Fin 25)), 4), (({1, 14, 21} : Finset (Fin 25)), 8), (({1, 17, 19} : Finset (Fin 25)), 14), (({1, 16, 20} : Finset (Fin 25)), 17), (({1, 23, 24} : Finset (Fin 25)), 17), (({1, 17, 22} : Finset (Fin 25)), 19), (({1, 15, 17} : Finset (Fin 25)), 10), (({1, 20, 22} : Finset (Fin 25)), 16), (({1, 18, 24} : Finset (Fin 25)), 18), (({1, 16, 24} : Finset (Fin 25)), 17), (({1, 16, 19} : Finset (Fin 25)), 13), (({1, 21, 24} : Finset (Fin 25)), 18), (({1, 16, 23} : Finset (Fin 25)), 17), (({1, 19, 23} : Finset (Fin 25)), 15), (({1, 18, 19} : Finset (Fin 25)), 11), (({1, 17, 23} : Finset (Fin 25)), 19), (({1, 17, 18} : Finset (Fin 25)), 14), (({1, 22, 23} : Finset (Fin 25)), 15), (({1, 16, 17} : Finset (Fin 25)), 12), (({1, 21, 22} : Finset (Fin 25)), 19), (({1, 15, 20} : Finset (Fin 25)), 16)]

theorem cases_of_reps (P : Finset (Fin 25) → Prop)
    (hinv : ∀ a : Aut MT, Pres a → ∀ c, P (actR a c) → P c)
    (hr : ∀ c ∈ REPS, P c) : ∀ w ∈ WIT, P w.1 := by
  refine reduce P (fun k c => actR (gl k) c) ?_ WIT REPS (by decide +kernel) hr
  intro k c h
  by_cases hk : k < 20
  · exact hinv _ (pres_fin ⟨k, hk⟩) c h
  · rw [gl_out k (by omega), actR_id] at h; exact h

end AG25Sym.DDB

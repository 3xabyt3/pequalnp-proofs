/-!
# FQGlue: statement glue for the eight-coordinate `Q := F s + F sᶜ` pieces (family 76397e124c34)

`x m = F (ofMask m)` for masks `m < 256`, `x 256 = a` (the `∃ a b` case of the A-structure).
`fqFact uf n` is the fact with index `n` (layout = tools/cube/fq2.py); every family lemma below proves
`FactHolds` from one hypothesis of the statement.  Unit-specific facts are the list `uf`.
-/

namespace Rup

noncomputable section

def ofMask (m : Nat) : Finset (Fin 8) := Finset.univ.filter (fun i => m.testBit i.val)

def xF (F : Finset (Fin 8) → ℤ) (a : ℤ) (m : Nat) : ℤ := if m < 256 then F (ofMask m) else a

def popc (m : Nat) : Nat := (List.range 8).countP (fun i => m.testBit i)

def pow2L (k : Nat) : List Int :=
  ((List.range (k + 1)).reverse.map (fun j => -((2 : Int) ^ j))) ++ (List.range (k + 1)).map (fun j => (2 : Int) ^ j)

def QV : List Int := [-33, -18, -6, 0, 3, 9, 12, 36]
def QMIN : List Int := [-18, -6, 0, 3, 9, 12, 36]
def TABF : List Int := [-1, -33, -2, -18, -4, -6, 2, -6, -2, 0, 1, 0, 4, 0, -1, 3, 2, 3, 1, 9, -4, 12, 4, 36]

/-- all sums of three values of `QV` -/
def IMG3 : List Int := [-99, -84, -72, -69, -66, -63, -57, -54, -51, -48, -45, -42, -39, -36, -33, -30, -27, -24, -21, -18, -15, -12, -9, -6, -3, 0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 42, 45, 48, 51, 54, 57, 60, 66, 72, 75, 81, 84, 108]

def fF (m : Nat) : Lin × Nat := (([(1, m)], 0), 0)
def pm (a b : Nat) : Nat := 2 ^ a + 2 ^ b
def fQ (a b : Nat) : Lin := ([(1, pm a b), (1, 255 - pm a b)], 0)
def dummyF : Fact := ([], 3, [0, 0])
def m3 (a b d : Nat) : Nat := 2 ^ a + 2 ^ b + 2 ^ d
def m4 (a b c d : Nat) : Nat := 2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d

def L13 (i j : Nat) : Lin :=
  ((1, pm i j) :: (List.range 8).map (fun k => (if k = i ∨ k = j then 0 else 1, pm i j + 2 ^ k)), -7)

def mob (m : Nat) : Lin :=
  (((List.range 256).filter (fun t => t &&& m == t)).map (fun t => ((-1 : Int) ^ (4 - popc t), t)), 0)

/-- Möbius form of the 4-set `{a,b,c,d}` (16 terms, sign `(-1)^(4-|t|)`) -/
def mob4 (a b c d : Nat) : Lin :=
  ([(1, 0), (-1, 2 ^ a), (-1, 2 ^ b), (1, pm a b), (-1, 2 ^ c), (1, pm a c), (1, pm b c), (-1, m3 a b c),
    (-1, 2 ^ d), (1, pm a d), (1, pm b d), (-1, m3 a b d), (1, pm c d), (-1, m3 a c d), (-1, m3 b c d),
    (1, m4 a b c d)], 0)

def fab : Lin × Nat := (([(1, 256)], 0), 0)

def fqFact (uf : List Fact) (n : Nat) : Fact :=
  if n < 256 then ([fF n], 1, pow2L (popc n))
  else if n < 320 then
    (let a := (n - 256) / 8; let b := (n - 256) % 8; if a < b then ([(fQ a b, 0)], 1, QV) else dummyF)
  else if n < 384 then
    (let a := (n - 320) / 8; let b := (n - 320) % 8; if a < b then ([fF (pm a b), (fQ a b, 0)], 4, TABF) else dummyF)
  else if n < 392 then ([fF (2 ^ (n - 384)), fF (255 - 2 ^ (n - 384))], 3, [0, 0, -1])
  else if n < 400 then ([fF (2 ^ (n - 392))], 1, [-2, 1])
  else if n = 400 then ([fF 0], 1, [1])
  else if n = 401 then ([fF 255], 1, [-1])
  else if n < 466 then
    (let a := (n - 402) / 8; let b := (n - 402) % 8; if a < b then ([(fQ a b, 0)], 1, QMIN) else dummyF)
  else if n = 466 then ([(fQ 0 1, 0)], 1, [-18])
  else if n < 979 then
    (let a := (n - 467) / 64; let b := (n - 467) / 8 % 8; let d := (n - 467) % 8
     if a < b ∧ b < d then
       ([(fQ a b, 0), (fQ a d, 0), (fQ b d, 0), fF (m3 a b d), fF (255 - m3 a b d)], 3, [0, 0, 1, 1, 1, -1])
     else dummyF)
  else if n < 5075 then
    (let a := (n - 979) / 512; let b := (n - 979) / 64 % 8; let c := (n - 979) / 8 % 8; let d := (n - 979) % 8
     if a < b ∧ b < c ∧ c < d then
       ([(((fQ a b).1 ++ (fQ a c).1 ++ (fQ b c).1, 0), 0), (((fQ a d).1 ++ (fQ b d).1 ++ (fQ c d).1, 0), 0),
         fF (m4 a b c d), fF (255 - m4 a b c d)], 3, [0, 0, 1, 1, -1])
     else dummyF)
  else if n < 5139 then
    (let i := (n - 5075) / 8; let j := (n - 5075) % 8; if i < j then ([(L13 i j, 3)], 1, [0]) else dummyF)
  else if n < 9235 then
    (let a := (n - 5139) / 512; let b := (n - 5139) / 64 % 8; let c := (n - 5139) / 8 % 8; let d := (n - 5139) % 8
     if a < b ∧ b < c ∧ c < d then ([(mob4 a b c d, 3)], 1, [0]) else dummyF)
  else if n = 9235 then ([fab], 1, [0, 1])
  else if n < 9244 then
    (let i := n - 9236; if 2 ≤ i then ([fab, (fQ 0 i, 0)], 6, [0]) else dummyF)
  else if n < 9252 then
    (let i := n - 9244; if 2 ≤ i then ([fab, (fQ 1 i, 0)], 6, [1]) else dummyF)
  else if n < 9260 then
    (let i := n - 9252
     if 2 ≤ i then (((List.range 8).filter (fun j => 2 ≤ j ∧ j ≠ i)).map
        (fun j => (fQ (min i j) (max i j), 0)), 5, [9, 2]) else dummyF)
  else if n < 9772 then
    (let a := (n - 9260) / 64; let b := (n - 9260) / 8 % 8; let c := (n - 9260) % 8
     if a < b ∧ b < c then ([(((fQ a b).1 ++ (fQ a c).1 ++ (fQ b c).1, 0), 0)], 1, IMG3) else dummyF)
  else if n < 13868 then
    (let a := (n - 9772) / 512; let b := (n - 9772) / 64 % 8; let c := (n - 9772) / 8 % 8; let d := (n - 9772) % 8
     if a < b ∧ b < c ∧ c < d then ([(((fQ a d).1 ++ (fQ b d).1 ++ (fQ c d).1, 0), 0)], 1, IMG3) else dummyF)
  else uf.getD (n - 13868) dummyF

/-! ### finite facts about masks (kernel `decide`) -/

theorem om_card : ∀ m < 256, (ofMask m).card = popc m := by decide +kernel

theorem om_compl : ∀ m < 256, ofMask (255 - m) = (ofMask m)ᶜ := by decide +kernel

theorem om1 : ∀ a : Fin 8, 2 ^ a.val < 256 ∧ ofMask (2 ^ a.val) = {a} := by decide +kernel

theorem om2 : ∀ a b : Fin 8, a < b → pm a.val b.val < 256 ∧ ofMask (pm a.val b.val) = {a, b} := by
  decide +kernel

theorem om3 : ∀ a b d : Fin 8, a < b → b < d →
    m3 a.val b.val d.val < 256 ∧ ofMask (m3 a.val b.val d.val) = {a, b, d} ∧
      insert d ({a, b} : Finset (Fin 8)) = {a, b, d} := by
  decide +kernel

theorem om4 : ∀ a b c d : Fin 8, a < b → b < c → c < d →
    m4 a.val b.val c.val d.val < 256 ∧ ofMask (m4 a.val b.val c.val d.val) = {a, b, c, d} ∧
      insert d ({a, b, c} : Finset (Fin 8)) = {a, b, c, d} := by
  decide +kernel

theorem om3k : ∀ i j k : Fin 8, i < j → k ≠ i → k ≠ j →
    pm i.val j.val + 2 ^ k.val < 256 ∧ ofMask (pm i.val j.val + 2 ^ k.val) = {i, j, k} := by
  decide +kernel

theorem om0 : ofMask 0 = ∅ := by decide +kernel
theorem om255 : ofMask 255 = Finset.univ := by decide +kernel

theorem xF_lt (F : Finset (Fin 8) → ℤ) (a : ℤ) {m : Nat} (h : m < 256) : xF F a m = F (ofMask m) := by
  simp [xF, h]

theorem xF_c (F : Finset (Fin 8) → ℤ) (a : ℤ) {m : Nat} (h : m < 256) :
    xF F a (255 - m) = F (ofMask m)ᶜ := by
  rw [xF_lt F a (by omega), om_compl m h]

theorem dvd_p2 (z : ℤ) (k : ℕ) (h : z ∣ (2 : ℤ) ^ k) : z ∈ pow2L k := by
  have h1 : z.natAbs ∣ 2 ^ k := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  obtain ⟨j, hj, hz⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
  unfold pow2L
  rw [List.mem_append, List.mem_map, List.mem_map]
  rcases Int.natAbs_eq z with h2 | h2
  · right; exact ⟨j, List.mem_range.mpr (by omega), by rw [h2, hz]; push_cast; ring⟩
  · left; exact ⟨j, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), by rw [h2, hz]; push_cast; ring⟩

/-- the 12-row pair table -/
abbrev TabS : Finset (ℤ × ℤ) := {(-1,-33),(-2,-18),(-4,-6),(2,-6),(-2,0),(1,0),(4,0),
    (-1,3),(2,3),(1,9),(-4,12),(4,36)}

theorem tab_cases (u v : ℤ) (h : (u, v) ∈ TabS) : tabl TABF u v = true ∧ QV.elem v = true := by
  simp only [TabS, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

section fam
variable (F : Finset (Fin 8) → ℤ) (a0 : ℤ)

theorem evalD_fF (m : Nat) : evalD (xF F a0) (fF m) = xF F a0 m := by
  simp [fF, evalD, evalL, evalTs]

theorem evalD_fQ (a b : Fin 8) (hab : a < b) :
    evalD (xF F a0) (fQ a.val b.val, 0) = F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ := by
  obtain ⟨h1, h2⟩ := om2 a b hab
  simp only [fQ, evalD, evalL, evalTs, if_true]
  rw [xF_lt F a0 h1, xF_c F a0 h1, h2]; ring

theorem fam_dom (hdvd : ∀ s, F s ∣ (2 : ℤ) ^ s.card) (m : Nat) (hm : m < 256) :
    FactHolds (xF F a0) ([fF m], 1, pow2L (popc m)) := by
  unfold FactHolds
  have e1 : evalD (xF F a0) (fF m) = F (ofMask m) := by rw [evalD_fF, xF_lt F a0 hm]
  have h1 := dvd_p2 _ _ (hdvd (ofMask m))
  rw [om_card m hm] at h1
  simp only [List.map]
  generalize evalD (xF F a0) (fF m) = u1 at e1 ⊢
  subst e1
  simpa [evalP] using h1

theorem fam_qpd (htab : ∀ i j : Fin 8, i ≠ j → (F {i, j}, F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ) ∈ TabS)
    (a b : Fin 8) (hab : a < b) : FactHolds (xF F a0) ([(fQ a.val b.val, 0)], 1, QV) := by
  unfold FactHolds
  have e1 := evalD_fQ F a0 a b hab
  have h1 := (tab_cases _ _ (htab a b (ne_of_lt hab))).2
  simp only [List.map]
  generalize evalD (xF F a0) (fQ a.val b.val, 0) = u1 at e1 ⊢
  subst e1
  simpa [evalP] using h1

theorem fam_tab (htab : ∀ i j : Fin 8, i ≠ j → (F {i, j}, F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ) ∈ TabS)
    (a b : Fin 8) (hab : a < b) :
    FactHolds (xF F a0) ([fF (pm a.val b.val), (fQ a.val b.val, 0)], 4, TABF) := by
  unfold FactHolds
  obtain ⟨h1, h2⟩ := om2 a b hab
  have e1 : evalD (xF F a0) (fF (pm a.val b.val)) = F {a, b} := by rw [evalD_fF, xF_lt F a0 h1, h2]
  have e2 := evalD_fQ F a0 a b hab
  have ht := (tab_cases _ _ (htab a b (ne_of_lt hab))).1
  simp only [List.map]
  generalize evalD (xF F a0) (fF (pm a.val b.val)) = u1 at e1 ⊢
  generalize evalD (xF F a0) (fQ a.val b.val, 0) = u2 at e2 ⊢
  subst e1 e2
  simpa [evalP] using ht

theorem fam_cmp (hQi : ∀ i : Fin 8, F {i} + F ({i} : Finset (Fin 8))ᶜ = 0) (i : Fin 8) :
    FactHolds (xF F a0) ([fF (2 ^ i.val), fF (255 - 2 ^ i.val)], 3, [0, 0, -1]) := by
  unfold FactHolds
  obtain ⟨h1, h2⟩ := om1 i
  have e1 : evalD (xF F a0) (fF (2 ^ i.val)) = F {i} := by rw [evalD_fF, xF_lt F a0 h1, h2]
  have e2 : evalD (xF F a0) (fF (255 - 2 ^ i.val)) = F ({i} : Finset (Fin 8))ᶜ := by
    rw [evalD_fF, xF_c F a0 h1, h2]
  have := hQi i
  simp only [List.map]
  generalize evalD (xF F a0) (fF (2 ^ i.val)) = u1 at e1 ⊢
  generalize evalD (xF F a0) (fF (255 - 2 ^ i.val)) = u2 at e2 ⊢
  simp [evalP, linsum]
  linarith

theorem fam_sng (hsing : ∀ i : Fin 8, F {i} = 1 ∨ F {i} = -2) (i : Fin 8) :
    FactHolds (xF F a0) ([fF (2 ^ i.val)], 1, [-2, 1]) := by
  unfold FactHolds
  obtain ⟨h1, h2⟩ := om1 i
  have e1 : evalD (xF F a0) (fF (2 ^ i.val)) = F {i} := by rw [evalD_fF, xF_lt F a0 h1, h2]
  simp only [List.map]
  generalize evalD (xF F a0) (fF (2 ^ i.val)) = u1 at e1 ⊢
  subst e1
  rcases hsing i with h | h <;> rw [h] <;> decide

theorem fam_e0 (h0 : F ∅ = 1) : FactHolds (xF F a0) ([fF 0], 1, [1]) := by
  unfold FactHolds
  have e1 : evalD (xF F a0) (fF 0) = 1 := by rw [evalD_fF, xF_lt F a0 (by norm_num), om0, h0]
  simp only [List.map, e1]; decide

theorem fam_eu (hU : F Finset.univ = -1) : FactHolds (xF F a0) ([fF 255], 1, [-1]) := by
  unfold FactHolds
  have e1 : evalD (xF F a0) (fF 255) = -1 := by rw [evalD_fF, xF_lt F a0 (by norm_num), om255, hU]
  simp only [List.map, e1]; decide

theorem qmin_of (v : ℤ) (h1 : QV.elem v = true) (h2 : -18 ≤ v) : QMIN.elem v = true := by
  have : v ∈ QV := by simpa using h1
  simp only [QV, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | omega

theorem fam_min (htab : ∀ i j : Fin 8, i ≠ j → (F {i, j}, F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ) ∈ TabS)
    (hmin : ∀ i j : Fin 8, F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ ≤ F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ)
    (h18 : F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ = -18)
    (a b : Fin 8) (hab : a < b) : FactHolds (xF F a0) ([(fQ a.val b.val, 0)], 1, QMIN) := by
  unfold FactHolds
  have e1 := evalD_fQ F a0 a b hab
  have h1 := (tab_cases _ _ (htab a b (ne_of_lt hab))).2
  have h2 := hmin a b
  rw [h18] at h2
  simp only [List.map]
  generalize evalD (xF F a0) (fQ a.val b.val, 0) = u1 at e1 ⊢
  subst e1
  simpa [evalP] using qmin_of _ h1 h2

theorem fam_q01 (h18 : F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ = -18) :
    FactHolds (xF F a0) ([(fQ 0 1, 0)], 1, [-18]) := by
  unfold FactHolds
  have e1 : evalD (xF F a0) (fQ 0 1, 0) = F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 0 1 (by decide)
  simp only [List.map, e1, h18]; decide

theorem fam_q3 (hQ8 : ∀ (i : Fin 8) (t : Finset (Fin 8)), i ∉ t →
      F (insert i t) + F (insert i t)ᶜ = F t + F tᶜ + ∑ k ∈ t, (F {i, k} + F ({i, k} : Finset (Fin 8))ᶜ))
    (a b d : Fin 8) (hab : a < b) (hbd : b < d) :
    FactHolds (xF F a0) ([(fQ a.val b.val, 0), (fQ a.val d.val, 0), (fQ b.val d.val, 0),
      fF (m3 a.val b.val d.val), fF (255 - m3 a.val b.val d.val)], 3, [0, 0, 1, 1, 1, -1]) := by
  unfold FactHolds
  obtain ⟨h1, h2, h3⟩ := om3 a b d hab hbd
  have e1 := evalD_fQ F a0 a b hab
  have e2 := evalD_fQ F a0 a d (hab.trans hbd)
  have e3 := evalD_fQ F a0 b d hbd
  have e4 : evalD (xF F a0) (fF (m3 a.val b.val d.val)) = F {a, b, d} := by
    rw [evalD_fF, xF_lt F a0 h1, h2]
  have e5 : evalD (xF F a0) (fF (255 - m3 a.val b.val d.val)) = F ({a, b, d} : Finset (Fin 8))ᶜ := by
    rw [evalD_fF, xF_c F a0 h1, h2]
  have hd : d ∉ ({a, b} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_gt (hab.trans hbd), ne_of_gt hbd⟩
  have e := hQ8 d {a, b} hd
  rw [Finset.sum_pair (ne_of_lt hab), h3, Finset.pair_comm d a, Finset.pair_comm d b] at e
  simp only [List.map]
  generalize evalD (xF F a0) (fQ a.val b.val, 0) = u1 at e1 ⊢
  generalize evalD (xF F a0) (fQ a.val d.val, 0) = u2 at e2 ⊢
  generalize evalD (xF F a0) (fQ b.val d.val, 0) = u3 at e3 ⊢
  generalize evalD (xF F a0) (fF (m3 a.val b.val d.val)) = u4 at e4 ⊢
  generalize evalD (xF F a0) (fF (255 - m3 a.val b.val d.val)) = u5 at e5 ⊢
  simp [evalP, linsum]
  linarith

theorem evalTs_fQ (a b : Fin 8) (hab : a < b) :
    evalTs (xF F a0) (fQ a.val b.val).1 = F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ := by
  have := evalD_fQ F a0 a b hab
  simpa [evalD, evalL, fQ] using this

theorem fam_q4 (hQ8 : ∀ (i : Fin 8) (t : Finset (Fin 8)), i ∉ t →
      F (insert i t) + F (insert i t)ᶜ = F t + F tᶜ + ∑ k ∈ t, (F {i, k} + F ({i, k} : Finset (Fin 8))ᶜ))
    (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    FactHolds (xF F a0) ([(((fQ a.val b.val).1 ++ (fQ a.val c.val).1 ++ (fQ b.val c.val).1, 0), 0),
      (((fQ a.val d.val).1 ++ (fQ b.val d.val).1 ++ (fQ c.val d.val).1, 0), 0),
      fF (m4 a.val b.val c.val d.val), fF (255 - m4 a.val b.val c.val d.val)], 3, [0, 0, 1, 1, -1]) := by
  unfold FactHolds
  obtain ⟨h1, h2, h3⟩ := om4 a b c d hab hbc hcd
  obtain ⟨-, -, h4⟩ := om3 a b c hab hbc
  have e1 : evalD (xF F a0) (((fQ a.val b.val).1 ++ (fQ a.val c.val).1 ++ (fQ b.val c.val).1, 0), 0) =
      (F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ) + (F {a, c} + F ({a, c} : Finset (Fin 8))ᶜ) +
        (F {b, c} + F ({b, c} : Finset (Fin 8))ᶜ) := by
    simp only [evalD, evalL, if_true, evalTs_append, add_zero]
    rw [evalTs_fQ F a0 a b hab, evalTs_fQ F a0 a c (hab.trans hbc), evalTs_fQ F a0 b c hbc]
  have e2 : evalD (xF F a0) (((fQ a.val d.val).1 ++ (fQ b.val d.val).1 ++ (fQ c.val d.val).1, 0), 0) =
      (F {a, d} + F ({a, d} : Finset (Fin 8))ᶜ) + (F {b, d} + F ({b, d} : Finset (Fin 8))ᶜ) +
        (F {c, d} + F ({c, d} : Finset (Fin 8))ᶜ) := by
    simp only [evalD, evalL, if_true, evalTs_append, add_zero]
    rw [evalTs_fQ F a0 a d (hab.trans (hbc.trans hcd)), evalTs_fQ F a0 b d (hbc.trans hcd),
      evalTs_fQ F a0 c d hcd]
  have e4 : evalD (xF F a0) (fF (m4 a.val b.val c.val d.val)) = F {a, b, c, d} := by
    rw [evalD_fF, xF_lt F a0 h1, h2]
  have e5 : evalD (xF F a0) (fF (255 - m4 a.val b.val c.val d.val)) = F ({a, b, c, d} : Finset (Fin 8))ᶜ := by
    rw [evalD_fF, xF_c F a0 h1, h2]
  have hc : c ∉ ({a, b} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_gt (hab.trans hbc), ne_of_gt hbc⟩
  have hd : d ∉ ({a, b, c} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_gt (hab.trans (hbc.trans hcd)), ne_of_gt (hbc.trans hcd), ne_of_gt hcd⟩
  have ea := hQ8 c {a, b} hc
  rw [Finset.sum_pair (ne_of_lt hab), h4, Finset.pair_comm c a, Finset.pair_comm c b] at ea
  have eb := hQ8 d {a, b, c} hd
  have ha : a ∉ ({b, c} : Finset (Fin 8)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hab, ne_of_lt (hab.trans hbc)⟩
  rw [Finset.sum_insert ha, Finset.sum_pair (ne_of_lt hbc), h3, Finset.pair_comm d a,
    Finset.pair_comm d b, Finset.pair_comm d c] at eb
  simp only [List.map]
  generalize evalD (xF F a0) (((fQ a.val b.val).1 ++ (fQ a.val c.val).1 ++ (fQ b.val c.val).1, 0), 0) = u1 at e1 ⊢
  generalize evalD (xF F a0) (((fQ a.val d.val).1 ++ (fQ b.val d.val).1 ++ (fQ c.val d.val).1, 0), 0) = u2 at e2 ⊢
  generalize evalD (xF F a0) (fF (m4 a.val b.val c.val d.val)) = u4 at e4 ⊢
  generalize evalD (xF F a0) (fF (255 - m4 a.val b.val c.val d.val)) = u5 at e5 ⊢
  simp [evalP, linsum]
  linarith

theorem evalTs_range8 (x : Nat → Int) (g : Nat → Int × Nat) :
    evalTs x ((List.range 8).map g) = ∑ k : Fin 8, (g k.val).1 * x (g k.val).2 := by
  simp [List.range_succ, evalTs, Fin.sum_univ_eight]; ring

theorem fam_h13 (hH13 : ∀ i j : Fin 8, i ≠ j →
      (3 : ℤ) ∣ (F {i, j} - 1) + ∑ k ∈ ({i, j} : Finset (Fin 8))ᶜ, (F {i, j, k} - 1))
    (i j : Fin 8) (hij : i < j) : FactHolds (xF F a0) ([(L13 i.val j.val, 3)], 1, [0]) := by
  unfold FactHolds
  obtain ⟨h1, h2⟩ := om2 i j hij
  have hterm : ∀ k : Fin 8, (if k.val = i.val ∨ k.val = j.val then (0 : ℤ) else 1) *
      xF F a0 (pm i.val j.val + 2 ^ k.val) = if k ∈ ({i, j} : Finset (Fin 8)) then 0 else F {i, j, k} := by
    intro k
    by_cases hk : k = i ∨ k = j
    · have : k.val = i.val ∨ k.val = j.val := by rcases hk with rfl | rfl <;> simp
      simp [this, hk]
    · have hk' : ¬ (k.val = i.val ∨ k.val = j.val) := by
        intro h; apply hk; rcases h with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      push Not at hk
      obtain ⟨h3, h4⟩ := om3k i j k hij hk.1 hk.2
      simp only [hk', if_false, one_mul, Finset.mem_insert, Finset.mem_singleton, hk.1, hk.2, or_self]
      rw [xF_lt F a0 h3, h4]
  have e : evalD (xF F a0) (L13 i.val j.val, 3) =
      ((F {i, j} - 1) + ∑ k ∈ ({i, j} : Finset (Fin 8))ᶜ, (F {i, j, k} - 1)) % 3 := by
    simp only [evalD, evalL, L13, evalTs, show (3 : Nat) ≠ 0 by decide, if_false]
    rw [evalTs_range8]
    simp only [hterm]
    rw [xF_lt F a0 h1, h2]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_compl, Finset.card_pair (ne_of_lt hij)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => k ∈ ({i, j} : Finset (Fin 8)))]
    rw [Finset.sum_ite_of_true (fun k hk => (Finset.mem_filter.mp hk).2),
      Finset.sum_ite_of_false (fun k hk => (Finset.mem_filter.mp hk).2)]
    simp only [Finset.sum_const_zero, zero_add]
    have : Finset.univ.filter (fun k => k ∉ ({i, j} : Finset (Fin 8))) = ({i, j} : Finset (Fin 8))ᶜ := by
      ext k; simp
    rw [this]
    simp; ring
  simp only [List.map]
  generalize evalD (xF F a0) (L13 i.val j.val, 3) = u1 at e ⊢
  subst e
  rw [Int.emod_eq_zero_of_dvd (hH13 i j (ne_of_lt hij))]
  decide


theorem fam_h12 (hD : ∀ i j : Fin 8, i ≠ j → ∀ s : Finset (Fin 8), s.card = 2 → i ∉ s → j ∉ s →
      (3 : ℤ) ∣ (F (insert i (insert j s)) - F (insert j s) - F (insert i s) + F s) -
        (F (insert i (insert j ∅)) - F (insert j ∅) - F (insert i ∅) + F ∅) -
        ∑ k ∈ s, ((F (insert i (insert j {k})) - F (insert j {k}) - F (insert i {k}) + F {k}) -
          (F (insert i (insert j ∅)) - F (insert j ∅) - F (insert i ∅) + F ∅)))
    (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    FactHolds (xF F a0) ([(mob4 a.val b.val c.val d.val, 3)], 1, [0]) := by
  unfold FactHolds
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hbd := hbc.trans hcd
  obtain ⟨g0, f0, -⟩ := om4 a b c d hab hbc hcd
  obtain ⟨g1, f1, -⟩ := om3 b c d hbc hcd
  obtain ⟨g2, f2, -⟩ := om3 a c d hac hcd
  obtain ⟨g3, f3, -⟩ := om3 a b d hab hbd
  obtain ⟨g4, f4, -⟩ := om3 a b c hab hbc
  obtain ⟨g5, f5⟩ := om2 a b hab
  obtain ⟨g6, f6⟩ := om2 a c hac
  obtain ⟨g7, f7⟩ := om2 a d had
  obtain ⟨g8, f8⟩ := om2 b c hbc
  obtain ⟨g9, f9⟩ := om2 b d hbd
  obtain ⟨g10, f10⟩ := om2 c d hcd
  obtain ⟨g11, f11⟩ := om1 a
  obtain ⟨g12, f12⟩ := om1 b
  obtain ⟨g13, f13⟩ := om1 c
  obtain ⟨g14, f14⟩ := om1 d
  have hcd' : c ≠ d := ne_of_lt hcd
  have h := hD a b (ne_of_lt hab) {c, d} (Finset.card_pair hcd')
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne_of_lt hac, ne_of_lt had⟩)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne_of_lt hbc, ne_of_lt hbd⟩)
  rw [Finset.sum_pair hcd'] at h
  simp only [LawfulSingleton.insert_empty_eq] at h
  have e : evalD (xF F a0) (mob4 a.val b.val c.val d.val, 3) =
      (F {a, b, c, d} - F {b, c, d} - F {a, c, d} - F {a, b, d} - F {a, b, c} + F {a, b} + F {a, c} +
        F {a, d} + F {b, c} + F {b, d} + F {c, d} - F {a} - F {b} - F {c} - F {d} + F ∅) % 3 := by
    simp only [evalD, evalL, mob4, evalTs, show (3 : Nat) ≠ 0 by decide, if_false]
    rw [xF_lt F a0 g0, xF_lt F a0 g1, xF_lt F a0 g2, xF_lt F a0 g3, xF_lt F a0 g4, xF_lt F a0 g5,
      xF_lt F a0 g6, xF_lt F a0 g7, xF_lt F a0 g8, xF_lt F a0 g9, xF_lt F a0 g10, xF_lt F a0 g11,
      xF_lt F a0 g12, xF_lt F a0 g13, xF_lt F a0 g14, xF_lt F a0 (show 0 < 256 by norm_num),
      f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, om0]
    congr 1; ring
  have hz : (F {a, b, c, d} - F {b, c, d} - F {a, c, d} - F {a, b, d} - F {a, b, c} + F {a, b} + F {a, c} +
        F {a, d} + F {b, c} + F {b, d} + F {c, d} - F {a} - F {b} - F {c} - F {d} + F ∅) % 3 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    convert h using 1
    simp only [Finset.pair_comm]
    ring_nf
  simp only [List.map]
  generalize evalD (xF F a0) (mob4 a.val b.val c.val d.val, 3) = u1 at e ⊢
  subst e
  rw [hz]
  decide

theorem img3_ok : ∀ x ∈ QV, ∀ y ∈ QV, ∀ z ∈ QV, IMG3.elem (x + y + z) = true := by decide

/-- a sum of three pair values `Q{a1,b1} + Q{a2,b2} + Q{a3,b3}` lies in `IMG3` -/
theorem fam_s3 (htab : ∀ i j : Fin 8, i ≠ j → (F {i, j}, F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ) ∈ TabS)
    (a1 b1 a2 b2 a3 b3 : Fin 8) (h1 : a1 < b1) (h2 : a2 < b2) (h3 : a3 < b3) :
    FactHolds (xF F a0) ([(((fQ a1.val b1.val).1 ++ (fQ a2.val b2.val).1 ++ (fQ a3.val b3.val).1, 0), 0)], 1, IMG3) := by
  unfold FactHolds
  have e : evalD (xF F a0) (((fQ a1.val b1.val).1 ++ (fQ a2.val b2.val).1 ++ (fQ a3.val b3.val).1, 0), 0) =
      (F {a1, b1} + F ({a1, b1} : Finset (Fin 8))ᶜ) + (F {a2, b2} + F ({a2, b2} : Finset (Fin 8))ᶜ) +
        (F {a3, b3} + F ({a3, b3} : Finset (Fin 8))ᶜ) := by
    simp only [evalD, evalL, if_true, evalTs_append, add_zero]
    rw [evalTs_fQ F a0 a1 b1 h1, evalTs_fQ F a0 a2 b2 h2, evalTs_fQ F a0 a3 b3 h3]
  have q1 := (tab_cases _ _ (htab a1 b1 (ne_of_lt h1))).2
  have q2 := (tab_cases _ _ (htab a2 b2 (ne_of_lt h2))).2
  have q3 := (tab_cases _ _ (htab a3 b3 (ne_of_lt h3))).2
  simp only [List.map]
  generalize evalD (xF F a0) (((fQ a1.val b1.val).1 ++ (fQ a2.val b2.val).1 ++ (fQ a3.val b3.val).1, 0), 0) = u at e ⊢
  subst e
  generalize F {a1, b1} + F ({a1, b1} : Finset (Fin 8))ᶜ = v1 at q1 ⊢
  generalize F {a2, b2} + F ({a2, b2} : Finset (Fin 8))ᶜ = v2 at q2 ⊢
  generalize F {a3, b3} + F ({a3, b3} : Finset (Fin 8))ᶜ = v3 at q3 ⊢
  simp only [List.elem_eq_mem, decide_eq_true_eq] at q1 q2 q3
  simpa [evalP] using img3_ok v1 q1 v2 q2 v3 q3

end fam

/-- the layout without the H14 block (statements without the `∃ a b` A-structure) -/
def fqFactM (uf : List Fact) (n : Nat) : Fact := if 9235 ≤ n ∧ n < 9260 then dummyF else fqFact uf n

theorem dummy_holds (x : Nat → Int) : FactHolds x dummyF := by
  unfold FactHolds dummyF; simp [evalP, linsum]

/-- all facts of the layout, from the statement's hypotheses (H14 block and unit facts as inputs) -/
theorem fq_facts (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (uf : List Fact)
    (hdvd : ∀ s, F s ∣ (2 : ℤ) ^ s.card)
    (h0 : F ∅ = 1) (hU : F Finset.univ = -1)
    (hQi : ∀ i : Fin 8, F {i} + F ({i} : Finset (Fin 8))ᶜ = 0)
    (hsing : ∀ i : Fin 8, F {i} = 1 ∨ F {i} = -2)
    (htab : ∀ i j : Fin 8, i ≠ j → (F {i, j}, F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ) ∈ TabS)
    (hQ8 : ∀ (i : Fin 8) (t : Finset (Fin 8)), i ∉ t →
      F (insert i t) + F (insert i t)ᶜ = F t + F tᶜ + ∑ k ∈ t, (F {i, k} + F ({i, k} : Finset (Fin 8))ᶜ))
    (hmin : ∀ i j : Fin 8, F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ ≤ F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ)
    (h18 : F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ = -18)
    (hD : ∀ i j : Fin 8, i ≠ j → ∀ s : Finset (Fin 8), s.card = 2 → i ∉ s → j ∉ s →
      (3 : ℤ) ∣ (F (insert i (insert j s)) - F (insert j s) - F (insert i s) + F s) -
        (F (insert i (insert j ∅)) - F (insert j ∅) - F (insert i ∅) + F ∅) -
        ∑ k ∈ s, ((F (insert i (insert j {k})) - F (insert j {k}) - F (insert i {k}) + F {k}) -
          (F (insert i (insert j ∅)) - F (insert j ∅) - F (insert i ∅) + F ∅)))
    (hH13 : ∀ i j : Fin 8, i ≠ j →
      (3 : ℤ) ∣ (F {i, j} - 1) + ∑ k ∈ ({i, j} : Finset (Fin 8))ᶜ, (F {i, j, k} - 1))
    (hu : ∀ f ∈ uf, FactHolds (xF F a0) f) :
    ∀ n, ¬ (9235 ≤ n ∧ n < 9260) → FactHolds (xF F a0) (fqFact uf n) := by
  intro n hn
  by_cases b1 : n < 256
  · simp only [fqFact, b1, ↓reduceIte]; exact fam_dom F a0 hdvd n b1
  by_cases b2 : n < 320
  · simp only [fqFact, b1, b2, ↓reduceIte]
    split_ifs with h
    · exact fam_qpd F a0 htab ⟨(n - 256) / 8, by omega⟩ ⟨(n - 256) % 8, by omega⟩ h
    · exact dummy_holds _
  by_cases b3 : n < 384
  · simp only [fqFact, b1, b2, b3, ↓reduceIte]
    split_ifs with h
    · exact fam_tab F a0 htab ⟨(n - 320) / 8, by omega⟩ ⟨(n - 320) % 8, by omega⟩ h
    · exact dummy_holds _
  by_cases b4 : n < 392
  · simp only [fqFact, b1, b2, b3, b4, ↓reduceIte]; exact fam_cmp F a0 hQi ⟨n - 384, by omega⟩
  by_cases b5 : n < 400
  · simp only [fqFact, b1, b2, b3, b4, b5, ↓reduceIte]; exact fam_sng F a0 hsing ⟨n - 392, by omega⟩
  by_cases b6 : n = 400
  · subst b6; simp only [fqFact]; exact fam_e0 F a0 h0
  by_cases b7 : n = 401
  · subst b7; simp only [fqFact]; exact fam_eu F a0 hU
  by_cases b8 : n < 466
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, ↓reduceIte]
    split_ifs with h
    · exact fam_min F a0 htab hmin h18 ⟨(n - 402) / 8, by omega⟩ ⟨(n - 402) % 8, by omega⟩ h
    · exact dummy_holds _
  by_cases b9 : n = 466
  · subst b9; simp only [fqFact]; exact fam_q01 F a0 h18
  by_cases b10 : n < 979
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ↓reduceIte]
    split_ifs with h
    · exact fam_q3 F a0 hQ8 ⟨(n - 467) / 64, by omega⟩ ⟨(n - 467) / 8 % 8, by omega⟩
        ⟨(n - 467) % 8, by omega⟩ h.1 h.2
    · exact dummy_holds _
  by_cases b11 : n < 5075
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, ↓reduceIte]
    split_ifs with h
    · exact fam_q4 F a0 hQ8 ⟨(n - 979) / 512, by omega⟩ ⟨(n - 979) / 64 % 8, by omega⟩
        ⟨(n - 979) / 8 % 8, by omega⟩ ⟨(n - 979) % 8, by omega⟩ h.1 h.2.1 h.2.2
    · exact dummy_holds _
  by_cases b12 : n < 5139
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, ↓reduceIte]
    split_ifs with h
    · exact fam_h13 F a0 hH13 ⟨(n - 5075) / 8, by omega⟩ ⟨(n - 5075) % 8, by omega⟩ h
    · exact dummy_holds _
  by_cases b13 : n < 9235
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, ↓reduceIte]
    split_ifs with h
    · exact fam_h12 F a0 hD ⟨(n - 5139) / 512, by omega⟩ ⟨(n - 5139) / 64 % 8, by omega⟩
        ⟨(n - 5139) / 8 % 8, by omega⟩ ⟨(n - 5139) % 8, by omega⟩ h.1 h.2.1 h.2.2
    · exact dummy_holds _
  by_cases b14 : n < 9260
  · exact absurd ⟨by omega, b14⟩ hn
  by_cases b15 : n < 9772
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      show ¬ n < 9244 by omega, show ¬ n < 9252 by omega, show n ≠ 9235 by omega, ↓reduceIte]
    split_ifs with h
    · exact fam_s3 F a0 htab ⟨(n - 9260) / 64, by omega⟩ ⟨(n - 9260) / 8 % 8, by omega⟩
        ⟨(n - 9260) / 64, by omega⟩ ⟨(n - 9260) % 8, by omega⟩
        ⟨(n - 9260) / 8 % 8, by omega⟩ ⟨(n - 9260) % 8, by omega⟩ h.1 (h.1.trans h.2) h.2
    · exact dummy_holds _
  by_cases b16 : n < 13868
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
      show ¬ n < 9244 by omega, show ¬ n < 9252 by omega, show n ≠ 9235 by omega, ↓reduceIte]
    split_ifs with h
    · exact fam_s3 F a0 htab ⟨(n - 9772) / 512, by omega⟩ ⟨(n - 9772) % 8, by omega⟩
        ⟨(n - 9772) / 64 % 8, by omega⟩ ⟨(n - 9772) % 8, by omega⟩
        ⟨(n - 9772) / 8 % 8, by omega⟩ ⟨(n - 9772) % 8, by omega⟩
        (h.1.trans (h.2.1.trans h.2.2)) (h.2.1.trans h.2.2) h.2.2
    · exact dummy_holds _
  · simp only [fqFact, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
      show ¬ n < 9244 by omega, show ¬ n < 9252 by omega, show n ≠ 9235 by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD]
    cases hx : uf[n - 13868]? with
    | none => exact dummy_holds _
    | some f => exact hu f (List.mem_of_getElem? hx)

/-! ### unit facts -/

theorem uf_F (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (m : Nat) (v : ℤ) (hm : m < 256) (h : F (ofMask m) = v) :
    FactHolds (xF F a0) ([fF m], 1, [v]) := by
  unfold FactHolds
  simp only [List.map, evalD_fF, xF_lt F a0 hm, h]
  simp [evalP]

theorem uf_Fne (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (m : Nat) (v : ℤ) (hm : m < 256) (h : F (ofMask m) ≠ v) :
    FactHolds (xF F a0) ([fF m], 2, [v]) := by
  unfold FactHolds
  simp only [List.map, evalD_fF, xF_lt F a0 hm]
  simp [evalP, h]

theorem uf_Q9 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : a < b)
    (h : ¬ (9 : ℤ) ∣ F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ) :
    FactHolds (xF F a0) ([(fQ a.val b.val, 0)], 5, [9, 1]) := by
  unfold FactHolds
  have e1 := evalD_fQ F a0 a b hab
  simp only [List.map]
  generalize evalD (xF F a0) (fQ a.val b.val, 0) = u at e1 ⊢
  subst e1
  have : (F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ) % 9 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  generalize F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ = v at this ⊢
  have h2 : (v % 9 != 0) = true := by simpa using this
  simp [evalP, List.filter, h2]

theorem uf_Q9d (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : a < b)
    (h : (9 : ℤ) ∣ F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ) :
    FactHolds (xF F a0) ([(fQ a.val b.val, 0)], 5, [9, 0]) := by
  unfold FactHolds
  have e1 := evalD_fQ F a0 a b hab
  simp only [List.map]
  generalize evalD (xF F a0) (fQ a.val b.val, 0) = u at e1 ⊢
  subst e1
  have : (F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ) % 9 = 0 := Int.emod_eq_zero_of_dvd h
  generalize F {a, b} + F ({a, b} : Finset (Fin 8))ᶜ = v at this ⊢
  simp [evalP, List.filter, this]

theorem fqM_facts (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (uf : List Fact)
    (H : ∀ n, ¬ (9235 ≤ n ∧ n < 9260) → FactHolds (xF F a0) (fqFact uf n)) :
    ∀ n, FactHolds (xF F a0) (fqFactM uf n) := by
  intro n
  unfold fqFactM
  split_ifs with h
  · exact dummy_holds _
  · exact H n h

/-! ### the A-structure (`∃ a b`, a, b ∈ {0, 1}): facts AB, C0, C1 -/

def Afun (F : Finset (Fin 8) → ℤ) (i : Fin 8) : Finset (Fin 8) :=
  (Finset.univ.erase i).filter fun j => ¬ (9 : ℤ) ∣ F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ

theorem xF_256 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) : xF F a0 256 = a0 := by simp [xF]

theorem evalD_fab (F : Finset (Fin 8) → ℤ) (a0 : ℤ) : evalD (xF F a0) fab = a0 := by
  simp [fab, evalD, evalL, evalTs, xF_256]

theorem case_fact (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (c : ℤ) (u : Fin 8) (i : Fin 8) (hu : u < i)
    (h : ¬ (9 : ℤ) ∣ F {u, i} + F ({u, i} : Finset (Fin 8))ᶜ ↔ a0 = c) :
    FactHolds (xF F a0) ([fab, (fQ u.val i.val, 0)], 6, [c]) := by
  unfold FactHolds
  have e1 := evalD_fQ F a0 u i hu
  simp only [List.map]
  rw [evalD_fab]
  generalize evalD (xF F a0) (fQ u.val i.val, 0) = v at e1 ⊢
  subst e1
  generalize F {u, i} + F ({u, i} : Finset (Fin 8))ᶜ = v at h ⊢
  rcases em ((9 : ℤ) ∣ v) with hd | hd
  · have hn : a0 ≠ c := fun e => (h.mpr e) hd
    have hz : v % 9 = 0 := Int.emod_eq_zero_of_dvd hd
    simp [evalP, hz, hn]
  · have he : a0 = c := h.mp hd
    have hz : v % 9 ≠ 0 := fun e => hd (Int.dvd_of_emod_eq_zero e)
    simp [evalP, hz, he]

/-! ### the A-structure: count facts CNT (exactly two non-multiples of 9 among Q{i,j}, j ∈ {2..7} \ {i}) -/

theorem cnt_key (v : ℤ) : (if ¬ (9 : ℤ) ∣ v then 1 else 0 : Nat) = if (v % 9 != 0) = true then 1 else 0 := by
  by_cases h : (9 : ℤ) ∣ v
  · have := Int.emod_eq_zero_of_dvd h; simp [h, this]
  · have : v % 9 ≠ 0 := fun e => h (Int.dvd_of_emod_eq_zero e); simp [h, this]

theorem cnt_core (v1 v2 v3 v4 v5 : ℤ)
    (h : ((if ¬ (9 : ℤ) ∣ v1 then 1 else 0) + ((if ¬ (9 : ℤ) ∣ v2 then 1 else 0) +
      ((if ¬ (9 : ℤ) ∣ v3 then 1 else 0) + ((if ¬ (9 : ℤ) ∣ v4 then 1 else 0) +
      (if ¬ (9 : ℤ) ∣ v5 then 1 else 0)))) : Nat) = 2) :
    evalP 5 [9, 2] [v1, v2, v3, v4, v5] = true := by
  rw [cnt_key, cnt_key, cnt_key, cnt_key, cnt_key] at h
  simp only [evalP, List.filter, List.headD, List.getD]
  simp only [show (5 : Int) ≠ 1 by decide, show (5 : Int) ≠ 2 by decide, show (5 : Int) ≠ 3 by decide,
    show (5 : Int) ≠ 4 by decide, ↓reduceIte]
  rcases Bool.eq_false_or_eq_true (v1 % 9 != 0) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (v2 % 9 != 0) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (v3 % 9 != 0) with h3 | h3 <;>
  rcases Bool.eq_false_or_eq_true (v4 % 9 != 0) with h4 | h4 <;>
  rcases Bool.eq_false_or_eq_true (v5 % 9 != 0) with h5 | h5 <;>
  simp only [h1, h2, h3, h4, h5] at h ⊢ <;> simp at h ⊢

theorem cnt_2 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {2, b} + F ({2, b} : Finset (Fin 8))ᶜ)
    (hc : ((Afun F 2).erase a).card = 2) :
    FactHolds (xF F a0) ([(fQ 2 3, 0), (fQ 2 4, 0), (fQ 2 5, 0), (fQ 2 6, 0), (fQ 2 7, 0)], 5, [9, 2]) := by
  have hS : (Afun F 2).erase a = ({3, 4, 5, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {2, j} + F ({2, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Afun, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  unfold FactHolds
  simp only [List.map]
  have e0 : evalD (xF F a0) (fQ 2 3, 0) = F {2, 3} + F ({2, 3} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 3 (by decide)
  have e1 : evalD (xF F a0) (fQ 2 4, 0) = F {2, 4} + F ({2, 4} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 4 (by decide)
  have e2 : evalD (xF F a0) (fQ 2 5, 0) = F {2, 5} + F ({2, 5} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 5 (by decide)
  have e3 : evalD (xF F a0) (fQ 2 6, 0) = F {2, 6} + F ({2, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 6 (by decide)
  have e4 : evalD (xF F a0) (fQ 2 7, 0) = F {2, 7} + F ({2, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 7 (by decide)
  generalize evalD (xF F a0) (fQ 2 3, 0) = w0 at e0 ⊢
  subst e0
  generalize evalD (xF F a0) (fQ 2 4, 0) = w1 at e1 ⊢
  subst e1
  generalize evalD (xF F a0) (fQ 2 5, 0) = w2 at e2 ⊢
  subst e2
  generalize evalD (xF F a0) (fQ 2 6, 0) = w3 at e3 ⊢
  subst e3
  generalize evalD (xF F a0) (fQ 2 7, 0) = w4 at e4 ⊢
  subst e4
  exact cnt_core _ _ _ _ _ hc

theorem cnt_3 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {3, b} + F ({3, b} : Finset (Fin 8))ᶜ)
    (hc : ((Afun F 3).erase a).card = 2) :
    FactHolds (xF F a0) ([(fQ 2 3, 0), (fQ 3 4, 0), (fQ 3 5, 0), (fQ 3 6, 0), (fQ 3 7, 0)], 5, [9, 2]) := by
  have hS : (Afun F 3).erase a = ({2, 4, 5, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {3, j} + F ({3, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Afun, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({4, 5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  rw [Finset.pair_comm (3 : Fin 8) 2] at hc
  unfold FactHolds
  simp only [List.map]
  have e0 : evalD (xF F a0) (fQ 2 3, 0) = F {2, 3} + F ({2, 3} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 3 (by decide)
  have e1 : evalD (xF F a0) (fQ 3 4, 0) = F {3, 4} + F ({3, 4} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 4 (by decide)
  have e2 : evalD (xF F a0) (fQ 3 5, 0) = F {3, 5} + F ({3, 5} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 5 (by decide)
  have e3 : evalD (xF F a0) (fQ 3 6, 0) = F {3, 6} + F ({3, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 6 (by decide)
  have e4 : evalD (xF F a0) (fQ 3 7, 0) = F {3, 7} + F ({3, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 7 (by decide)
  generalize evalD (xF F a0) (fQ 2 3, 0) = w0 at e0 ⊢
  subst e0
  generalize evalD (xF F a0) (fQ 3 4, 0) = w1 at e1 ⊢
  subst e1
  generalize evalD (xF F a0) (fQ 3 5, 0) = w2 at e2 ⊢
  subst e2
  generalize evalD (xF F a0) (fQ 3 6, 0) = w3 at e3 ⊢
  subst e3
  generalize evalD (xF F a0) (fQ 3 7, 0) = w4 at e4 ⊢
  subst e4
  exact cnt_core _ _ _ _ _ hc

theorem cnt_4 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {4, b} + F ({4, b} : Finset (Fin 8))ᶜ)
    (hc : ((Afun F 4).erase a).card = 2) :
    FactHolds (xF F a0) ([(fQ 2 4, 0), (fQ 3 4, 0), (fQ 4 5, 0), (fQ 4 6, 0), (fQ 4 7, 0)], 5, [9, 2]) := by
  have hS : (Afun F 4).erase a = ({2, 3, 5, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {4, j} + F ({4, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Afun, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  rw [Finset.pair_comm (4 : Fin 8) 2] at hc
  rw [Finset.pair_comm (4 : Fin 8) 3] at hc
  unfold FactHolds
  simp only [List.map]
  have e0 : evalD (xF F a0) (fQ 2 4, 0) = F {2, 4} + F ({2, 4} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 4 (by decide)
  have e1 : evalD (xF F a0) (fQ 3 4, 0) = F {3, 4} + F ({3, 4} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 4 (by decide)
  have e2 : evalD (xF F a0) (fQ 4 5, 0) = F {4, 5} + F ({4, 5} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 4 5 (by decide)
  have e3 : evalD (xF F a0) (fQ 4 6, 0) = F {4, 6} + F ({4, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 4 6 (by decide)
  have e4 : evalD (xF F a0) (fQ 4 7, 0) = F {4, 7} + F ({4, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 4 7 (by decide)
  generalize evalD (xF F a0) (fQ 2 4, 0) = w0 at e0 ⊢
  subst e0
  generalize evalD (xF F a0) (fQ 3 4, 0) = w1 at e1 ⊢
  subst e1
  generalize evalD (xF F a0) (fQ 4 5, 0) = w2 at e2 ⊢
  subst e2
  generalize evalD (xF F a0) (fQ 4 6, 0) = w3 at e3 ⊢
  subst e3
  generalize evalD (xF F a0) (fQ 4 7, 0) = w4 at e4 ⊢
  subst e4
  exact cnt_core _ _ _ _ _ hc

theorem cnt_5 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {5, b} + F ({5, b} : Finset (Fin 8))ᶜ)
    (hc : ((Afun F 5).erase a).card = 2) :
    FactHolds (xF F a0) ([(fQ 2 5, 0), (fQ 3 5, 0), (fQ 4 5, 0), (fQ 5 6, 0), (fQ 5 7, 0)], 5, [9, 2]) := by
  have hS : (Afun F 5).erase a = ({2, 3, 4, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {5, j} + F ({5, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Afun, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  rw [Finset.pair_comm (5 : Fin 8) 2] at hc
  rw [Finset.pair_comm (5 : Fin 8) 3] at hc
  rw [Finset.pair_comm (5 : Fin 8) 4] at hc
  unfold FactHolds
  simp only [List.map]
  have e0 : evalD (xF F a0) (fQ 2 5, 0) = F {2, 5} + F ({2, 5} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 5 (by decide)
  have e1 : evalD (xF F a0) (fQ 3 5, 0) = F {3, 5} + F ({3, 5} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 5 (by decide)
  have e2 : evalD (xF F a0) (fQ 4 5, 0) = F {4, 5} + F ({4, 5} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 4 5 (by decide)
  have e3 : evalD (xF F a0) (fQ 5 6, 0) = F {5, 6} + F ({5, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 5 6 (by decide)
  have e4 : evalD (xF F a0) (fQ 5 7, 0) = F {5, 7} + F ({5, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 5 7 (by decide)
  generalize evalD (xF F a0) (fQ 2 5, 0) = w0 at e0 ⊢
  subst e0
  generalize evalD (xF F a0) (fQ 3 5, 0) = w1 at e1 ⊢
  subst e1
  generalize evalD (xF F a0) (fQ 4 5, 0) = w2 at e2 ⊢
  subst e2
  generalize evalD (xF F a0) (fQ 5 6, 0) = w3 at e3 ⊢
  subst e3
  generalize evalD (xF F a0) (fQ 5 7, 0) = w4 at e4 ⊢
  subst e4
  exact cnt_core _ _ _ _ _ hc

theorem cnt_6 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {6, b} + F ({6, b} : Finset (Fin 8))ᶜ)
    (hc : ((Afun F 6).erase a).card = 2) :
    FactHolds (xF F a0) ([(fQ 2 6, 0), (fQ 3 6, 0), (fQ 4 6, 0), (fQ 5 6, 0), (fQ 6 7, 0)], 5, [9, 2]) := by
  have hS : (Afun F 6).erase a = ({2, 3, 4, 5, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {6, j} + F ({6, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Afun, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4, 5, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 5, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  rw [Finset.pair_comm (6 : Fin 8) 2] at hc
  rw [Finset.pair_comm (6 : Fin 8) 3] at hc
  rw [Finset.pair_comm (6 : Fin 8) 4] at hc
  rw [Finset.pair_comm (6 : Fin 8) 5] at hc
  unfold FactHolds
  simp only [List.map]
  have e0 : evalD (xF F a0) (fQ 2 6, 0) = F {2, 6} + F ({2, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 6 (by decide)
  have e1 : evalD (xF F a0) (fQ 3 6, 0) = F {3, 6} + F ({3, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 6 (by decide)
  have e2 : evalD (xF F a0) (fQ 4 6, 0) = F {4, 6} + F ({4, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 4 6 (by decide)
  have e3 : evalD (xF F a0) (fQ 5 6, 0) = F {5, 6} + F ({5, 6} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 5 6 (by decide)
  have e4 : evalD (xF F a0) (fQ 6 7, 0) = F {6, 7} + F ({6, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 6 7 (by decide)
  generalize evalD (xF F a0) (fQ 2 6, 0) = w0 at e0 ⊢
  subst e0
  generalize evalD (xF F a0) (fQ 3 6, 0) = w1 at e1 ⊢
  subst e1
  generalize evalD (xF F a0) (fQ 4 6, 0) = w2 at e2 ⊢
  subst e2
  generalize evalD (xF F a0) (fQ 5 6, 0) = w3 at e3 ⊢
  subst e3
  generalize evalD (xF F a0) (fQ 6 7, 0) = w4 at e4 ⊢
  subst e4
  exact cnt_core _ _ _ _ _ hc

theorem cnt_7 (F : Finset (Fin 8) → ℤ) (a0 : ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {7, b} + F ({7, b} : Finset (Fin 8))ᶜ)
    (hc : ((Afun F 7).erase a).card = 2) :
    FactHolds (xF F a0) ([(fQ 2 7, 0), (fQ 3 7, 0), (fQ 4 7, 0), (fQ 5 7, 0), (fQ 6 7, 0)], 5, [9, 2]) := by
  have hS : (Afun F 7).erase a = ({2, 3, 4, 5, 6} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {7, j} + F ({7, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Afun, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4, 5, 6} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))), Finset.sum_singleton] at hc
  rw [Finset.pair_comm (7 : Fin 8) 2] at hc
  rw [Finset.pair_comm (7 : Fin 8) 3] at hc
  rw [Finset.pair_comm (7 : Fin 8) 4] at hc
  rw [Finset.pair_comm (7 : Fin 8) 5] at hc
  rw [Finset.pair_comm (7 : Fin 8) 6] at hc
  unfold FactHolds
  simp only [List.map]
  have e0 : evalD (xF F a0) (fQ 2 7, 0) = F {2, 7} + F ({2, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 2 7 (by decide)
  have e1 : evalD (xF F a0) (fQ 3 7, 0) = F {3, 7} + F ({3, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 3 7 (by decide)
  have e2 : evalD (xF F a0) (fQ 4 7, 0) = F {4, 7} + F ({4, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 4 7 (by decide)
  have e3 : evalD (xF F a0) (fQ 5 7, 0) = F {5, 7} + F ({5, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 5 7 (by decide)
  have e4 : evalD (xF F a0) (fQ 6 7, 0) = F {6, 7} + F ({6, 7} : Finset (Fin 8))ᶜ :=
    evalD_fQ F a0 6 7 (by decide)
  generalize evalD (xF F a0) (fQ 2 7, 0) = w0 at e0 ⊢
  subst e0
  generalize evalD (xF F a0) (fQ 3 7, 0) = w1 at e1 ⊢
  subst e1
  generalize evalD (xF F a0) (fQ 4 7, 0) = w2 at e2 ⊢
  subst e2
  generalize evalD (xF F a0) (fQ 5 7, 0) = w3 at e3 ⊢
  subst e3
  generalize evalD (xF F a0) (fQ 6 7, 0) = w4 at e4 ⊢
  subst e4
  exact cnt_core _ _ _ _ _ hc

theorem fq_h14 (F : Finset (Fin 8) → ℤ) (uf : List Fact)
    (hab : ∃ a b : Fin 8, a ≠ b ∧ (Afun F a).card = 6 ∧ (Afun F b).card = 0 ∧
      Afun F a = (Finset.univ.erase a).erase b ∧
      (∀ i, i ≠ a → i ≠ b → (Afun F i).card = 3 ∧ a ∈ Afun F i ∧ ((Afun F i).erase a).card = 2) ∧
      (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)) :
    ∃ a0 : ℤ, ((Afun F 0).card ≤ 3 → a0 = 1) ∧ (¬ (Afun F 0).card ≤ 3 → a0 = 0) ∧
      ∀ n, 9235 ≤ n → n < 9260 → FactHolds (xF F a0) (fqFact uf n) := by
  obtain ⟨a, b, hne, h6, h0, hAa, hi, ha, hb⟩ := hab
  have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · exact absurd rfl hne
  have hdivb : ∀ j, j ≠ b → (9 : ℤ) ∣ F {b, j} + F ({b, j} : Finset (Fin 8))ᶜ := by
    intro j hj
    have := Finset.card_eq_zero.mp h0
    unfold Afun at this
    rw [Finset.filter_eq_empty_iff] at this
    have := this (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    simpa using this
  have hnda : ∀ j, j ≠ a → j ≠ b → ¬ (9 : ℤ) ∣ F {a, j} + F ({a, j} : Finset (Fin 8))ᶜ := by
    intro j hja hjb
    have hm : j ∈ Afun F a := by
      rw [hAa]; simp [hja, hjb]
    unfold Afun at hm
    exact (Finset.mem_filter.mp hm).2
  refine ⟨(a.val : ℤ), ?_, ?_, ?_⟩
  · intro h3
    rcases ha with rfl | rfl
    · rw [h6] at h3; omega
    · rfl
  · intro h3
    rcases ha with rfl | rfl
    · rfl
    · rcases hb with rfl | rfl
      · rw [h0] at h3; omega
      · exact absurd rfl hne
  intro n hn1 hn2
  by_cases b1 : n = 9235
  · subst b1
    have e : fqFact uf 9235 = ([fab], 1, [0, 1]) := rfl
    rw [e]
    unfold FactHolds
    simp only [List.map]
    rw [evalD_fab]
    rcases ha with rfl | rfl <;> decide
  by_cases b2 : n < 9244
  · simp only [fqFact, show ¬ n < 256 by omega, show ¬ n < 320 by omega, show ¬ n < 384 by omega,
      show ¬ n < 392 by omega, show ¬ n < 400 by omega, show n ≠ 400 by omega, show n ≠ 401 by omega,
      show ¬ n < 466 by omega, show n ≠ 466 by omega, show ¬ n < 979 by omega, show ¬ n < 5075 by omega,
      show ¬ n < 5139 by omega, show ¬ n < 9235 by omega, b1, b2, ↓reduceIte]
    split_ifs with h
    · apply case_fact F _ 0 0 ⟨n - 9236, by omega⟩ (by simp only [Fin.lt_def]; simp; omega)
      have hi0 : (⟨n - 9236, by omega⟩ : Fin 8) ≠ 0 := by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega
      have hi1 : (⟨n - 9236, by omega⟩ : Fin 8) ≠ 1 := by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact iff_of_true (hnda _ hi0 hi1) (by simp)
      · exact iff_of_false (fun h' => h' (hdivb _ hi0)) (by simp)
      · exact absurd rfl hne
    · exact dummy_holds _
  by_cases b3 : n < 9252
  · simp only [fqFact, show ¬ n < 256 by omega, show ¬ n < 320 by omega, show ¬ n < 384 by omega,
      show ¬ n < 392 by omega, show ¬ n < 400 by omega, show n ≠ 400 by omega, show n ≠ 401 by omega,
      show ¬ n < 466 by omega, show n ≠ 466 by omega, show ¬ n < 979 by omega, show ¬ n < 5075 by omega,
      show ¬ n < 5139 by omega, show ¬ n < 9235 by omega, b1, b2, b3, ↓reduceIte]
    split_ifs with h
    · apply case_fact F _ 1 1 ⟨n - 9244, by omega⟩ (by simp only [Fin.lt_def]; simp; omega)
      have hi0 : (⟨n - 9244, by omega⟩ : Fin 8) ≠ 0 := by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega
      have hi1 : (⟨n - 9244, by omega⟩ : Fin 8) ≠ 1 := by intro h'; rw [Fin.ext_iff] at h'; simp at h'; omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact iff_of_false (fun h' => h' (hdivb _ hi1)) (by simp)
      · exact iff_of_true (hnda _ hi1 hi0) (by simp)
      · exact absurd rfl hne
    · exact dummy_holds _
  have hPb : ∀ i : Fin 8, i ≠ b → (9 : ℤ) ∣ F {i, b} + F ({i, b} : Finset (Fin 8))ᶜ := by
    intro i hib; rw [Finset.pair_comm]; exact hdivb i hib
  have hab0 : a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6 ∧ a ≠ 7 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 6 ∧ b ≠ 7 := by
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨a2, a3, a4, a5, a6, a7, b2', b3', b4, b5, b6, b7⟩ := hab0
  have hlt : n < 9254 ∨ n = 9254 ∨ n = 9255 ∨ n = 9256 ∨ n = 9257 ∨ n = 9258 ∨ n = 9259 := by omega
  rcases hlt with h | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fqFact, show ¬ n < 256 by omega, show ¬ n < 320 by omega, show ¬ n < 384 by omega,
      show ¬ n < 392 by omega, show ¬ n < 400 by omega, show n ≠ 400 by omega, show n ≠ 401 by omega,
      show ¬ n < 466 by omega, show n ≠ 466 by omega, show ¬ n < 979 by omega, show ¬ n < 5075 by omega,
      show ¬ n < 5139 by omega, show ¬ n < 9235 by omega, b1, b2, b3, hn2, ↓reduceIte,
      show ¬ 2 ≤ n - 9252 by omega]
    exact dummy_holds _
  · have e : fqFact uf 9254 = ([(fQ 2 3, 0), (fQ 2 4, 0), (fQ 2 5, 0), (fQ 2 6, 0), (fQ 2 7, 0)], 5, [9, 2]) := rfl
    rw [e]
    exact cnt_2 F _ a b hab' (hPb 2 (Ne.symm b2')) (hi 2 (Ne.symm a2) (Ne.symm b2')).2.2
  · have e : fqFact uf 9255 = ([(fQ 2 3, 0), (fQ 3 4, 0), (fQ 3 5, 0), (fQ 3 6, 0), (fQ 3 7, 0)], 5, [9, 2]) := rfl
    rw [e]
    exact cnt_3 F _ a b hab' (hPb 3 (Ne.symm b3')) (hi 3 (Ne.symm a3) (Ne.symm b3')).2.2
  · have e : fqFact uf 9256 = ([(fQ 2 4, 0), (fQ 3 4, 0), (fQ 4 5, 0), (fQ 4 6, 0), (fQ 4 7, 0)], 5, [9, 2]) := rfl
    rw [e]
    exact cnt_4 F _ a b hab' (hPb 4 (Ne.symm b4)) (hi 4 (Ne.symm a4) (Ne.symm b4)).2.2
  · have e : fqFact uf 9257 = ([(fQ 2 5, 0), (fQ 3 5, 0), (fQ 4 5, 0), (fQ 5 6, 0), (fQ 5 7, 0)], 5, [9, 2]) := rfl
    rw [e]
    exact cnt_5 F _ a b hab' (hPb 5 (Ne.symm b5)) (hi 5 (Ne.symm a5) (Ne.symm b5)).2.2
  · have e : fqFact uf 9258 = ([(fQ 2 6, 0), (fQ 3 6, 0), (fQ 4 6, 0), (fQ 5 6, 0), (fQ 6 7, 0)], 5, [9, 2]) := rfl
    rw [e]
    exact cnt_6 F _ a b hab' (hPb 6 (Ne.symm b6)) (hi 6 (Ne.symm a6) (Ne.symm b6)).2.2
  · have e : fqFact uf 9259 = ([(fQ 2 7, 0), (fQ 3 7, 0), (fQ 4 7, 0), (fQ 5 7, 0), (fQ 6 7, 0)], 5, [9, 2]) := rfl
    rw [e]
    exact cnt_7 F _ a b hab' (hPb 7 (Ne.symm b7)) (hi 7 (Ne.symm a7) (Ne.symm b7)).2.2


end

end Rup

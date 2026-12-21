/-! ### glue: the statement's objects (copied from the statement, closed) -/

namespace Fee869

abbrev initialC : Finset (Fin 25) := {0,1,5,6,13,23}
abbrev zeroC (i : Fin 25) (j : Fin 30) : Prop :=
    if j.val < 25 then i.val % 5 ≠ (j.val / 5 * (i.val / 5) + j.val % 5) % 5
    else i.val / 5 ≠ j.val - 25
abbrev coversC (S : Finset (Fin 25)) (i : Fin 25) (j : Fin 30) : Prop := i ∈ S ∧ ∀ x ∈ S, zeroC x j
abbrev pinsC : Finset (Fin 25 × Fin 30) := {(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)}
abbrev optionsC : List ℕ := [1164,1304,1416,1808,3084,3336,4364,5648,6156,6408,6528,16784,17160,17680,18696,18704,19200,20500,20996,21248,34056,82184,82688,98568,99584,132232,133132,133380,137472,164872,164992,165892,166144,169984,197760,278800,295944,297216,297984,328208,332800,394248,397568,525448,540936,544772,557320,557328,558088,590088,606216,606464,656392,656400,656512,656896,659968,672000,787464,787968,1050888,1051904,1067024,1083648,1148928,1181952,1184768,1246208,1442816,1445888,1573904,1708032,2099464,2099472,2113560,2361352,2492416,2753536,4210952,6292736,16793864,16795904,17302536,17334528,18876672,19398912,20971784]
abbrev pairC := fun n : ℕ =>
    let h := if n < 398 then n else n + 1
    let code := optionsC.getD (h / 10) 0
    let B := Finset.univ.filter fun i : Fin 25 => code.testBit i.val = true
    (B, ((initialC ∪ B).sort (· ≤ ·)).getD (h % 10) 0)
abbrev restC := fun (B : Finset (Fin 25)) (L : Fin 6 → Finset (Fin 25)) (i : Fin 25) =>
    Finset.univ.filter fun j : Fin 30 =>
      (i,j) ∈ pinsC ∨ (zeroC i j ∧ ¬ coversC initialC i j ∧ ¬ coversC B i j ∧ ∀ k, ¬ coversC (L k) i j)

def bitsOf : List Bool → ℕ := @List.rec Bool (fun _ => ℕ) 0 (fun b _ ih => Nat.bit b ih)

lemma testBit_bitsOf : ∀ (l : List Bool) (r : ℕ), (bitsOf l).testBit r = l.getD r false
  | [], r => by simp [bitsOf]
  | b :: l, 0 => by
    show (Nat.bit b (bitsOf l)).testBit 0 = _
    rw [Nat.testBit_bit_zero]; rfl
  | b :: l, r + 1 => by
    show (Nat.bit b (bitsOf l)).testBit (r + 1) = _
    rw [Nat.testBit_bit_succ, testBit_bitsOf l r]; rfl

/-- slot mask of `L k` over the rows `Sr 0 … Sr (n-1)` -/
def tm (n : ℕ) (Sr : ℕ → Fin 25) (L : Fin 6 → Finset (Fin 25)) (k : Fin 6) : ℕ :=
  bitsOf ((List.range n).map (fun r => decide (Sr r ∈ L k)))

lemma testBit_tm (n : ℕ) (Sr : ℕ → Fin 25) (L : Fin 6 → Finset (Fin 25)) (k : Fin 6) (r : ℕ) :
    (tm n Sr L k).testBit r = true ↔ r < n ∧ Sr r ∈ L k := by
  unfold tm
  rw [testBit_bitsOf]
  by_cases hr : r < n
  · simp [List.getD_eq_getElem?_getD, hr]
  · simp [List.getD_eq_getElem?_getD, hr]

theorem glue (n : ℕ) (Sr : ℕ → Fin 25) (Zf Nf : ℕ → ℕ) (Pc : ℕ → Fin 30)
    (B : Finset (Fin 25)) (L : Fin 6 → Finset (Fin 25))
    (hs : search Zf Nf n [] (List.replicate 6 (0, 2 ^ 30 - 1)) = false)
    (hZ : ∀ r : Fin n, ∀ j : Fin 30, zeroC (Sr r.val) j → (Zf r.val).testBit j.val = true)
    (hN : ∀ r : Fin n, ∀ j : Fin 30, (Nf r.val).testBit j.val = true →
      zeroC (Sr r.val) j ∧ ¬ coversC initialC (Sr r.val) j ∧ ¬ coversC B (Sr r.val) j)
    (hP : ∀ r : Fin n, (Nf r.val).testBit 30 = true →
      (Sr r.val, Pc r.val) ∈ pinsC ∧ (Nf r.val).testBit (Pc r.val).val = false)
    (hlt : ∀ r : Fin n, Nf r.val < 2 ^ 31)
    (hL : ∀ r : Fin n, (restC B L (Sr r.val)).card ≤ 1) : False := by
  let G := List.ofFn (fun k : Fin 6 => tm n Sr L k)
  apply no_family n Zf Nf hs G (by simp [G])
  · intro t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases h : (tm n Sr L k).testBit i
    · rfl
    · exact absurd ((testBit_tm n Sr L k i).1 h).1 (by omega)
  · intro r hr i j hi hj
    -- the map from set bits of the uncovered needs to columns of `rest`
    have key : ∀ i, ((Nf r).testBit i = true ∧ ¬ covF n Zf G r i) →
        (if h : i < 30 then (⟨i, h⟩ : Fin 30) else Pc r) ∈ restC B L (Sr r) ∧ i ≤ 30 := by
      intro i ⟨h1, h2⟩
      have hi31 : i < 31 := by
        by_contra hc
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt ⟨r, hr⟩)
          (Nat.pow_le_pow_right (by norm_num) (by omega : 31 ≤ i)))
        rw [this] at h1; exact absurd h1 (by simp)
      refine ⟨?_, by omega⟩
      by_cases h30 : i < 30
      · simp only [h30, ↓reduceDIte]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        right
        obtain ⟨z1, z2, z3⟩ := hN ⟨r, hr⟩ ⟨i, h30⟩ h1
        refine ⟨z1, z2, z3, fun k hk => h2 ⟨tm n Sr L k, ?_, ?_, h30, ?_⟩⟩
        · exact List.mem_ofFn.2 ⟨k, rfl⟩
        · exact (testBit_tm n Sr L k r).2 ⟨hr, hk.1⟩
        · intro r' hr' ht
          exact hZ ⟨r', hr'⟩ ⟨i, h30⟩ (hk.2 _ ((testBit_tm n Sr L k r').1 ht).2)
      · simp only [h30, ↓reduceDIte]
        have : i = 30 := by omega
        subst this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        left
        exact (hP ⟨r, hr⟩ h1).1
    obtain ⟨ki, ki30⟩ := key i hi
    obtain ⟨kj, kj30⟩ := key j hj
    have heq := Finset.card_le_one.1 (hL ⟨r, hr⟩) _ ki _ kj
    by_cases h1 : i < 30 <;> by_cases h2 : j < 30
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Fin.val heq
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj30 : j = 30 := by omega
      subst hj30
      have := (hP ⟨r, hr⟩ hj.1).2
      rw [← heq] at this
      rw [this] at hi; exact absurd hi.1 (by simp)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hi30 : i = 30 := by omega
      subst hi30
      have := (hP ⟨r, hr⟩ hi.1).2
      rw [heq] at this
      rw [this] at hj; exact absurd hj.1 (by simp)
    · omega

end Fee869

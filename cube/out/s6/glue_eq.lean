import Mathlib

set_option Elab.async false

/-!
# S6Lib: relabelling {2..7} for the eight-coordinate `Q := F s + F sᶜ` pieces (tools/cube, idea #5 step 2,
2026-12-17).  Kernel only.

* `core_map`: the FQ hypotheses used by the cube certificate (`Core`, = the arguments of `Rup.fq_facts`) are
  invariant under `F ↦ F ∘ (map σ)` for any permutation σ of `Fin 8` fixing 0 and 1.
* `canonB` (kernel decide over 2^15 graphs): every 2-regular graph on {2..7} is the image of HEX (2-3-4-5-6-7-2) or
  TRI (234 + 567) under one of the 70 relabellings in `PL`.
* `reduce`: the A-structure (`∃ a b …`) makes the non-9-divisible pairs inside {2..7} 2-regular, so an FQ unit with
  the A-structure follows from the 4 canonical statements `CaseStmt u0 A G` (A ∈ {0,1}, G ∈ {HEX, TRI}), each
  a pinned cube instance (`tools/cube/s6.py`).
-/

namespace S6

open Finset

abbrev Ueq (v : ℤ) : Prop := v = 1
abbrev Une (v : ℤ) : Prop := ¬ v = 1

/-- the FQ hypotheses used by the cube certificate (the arguments of `Rup.fq_facts`), `Q` unfolded -/
def Core (F : Finset (Fin 8) → ℤ) : Prop :=
  (∀ s, F s ∣ (2 : ℤ) ^ s.card) ∧ F ∅ = 1 ∧ F Finset.univ = -1 ∧
  (∀ i : Fin 8, F {i} + F ({i} : Finset (Fin 8))ᶜ = 0) ∧
  (∀ i : Fin 8, F {i} = 1 ∨ F {i} = -2) ∧
  (∀ i j : Fin 8, i ≠ j → (F {i, j}, F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ) ∈
    ({(-1,-33),(-2,-18),(-4,-6),(2,-6),(-2,0),(1,0),(4,0),
      (-1,3),(2,3),(1,9),(-4,12),(4,36)} : Finset (ℤ × ℤ))) ∧
  (∀ (i : Fin 8) (t : Finset (Fin 8)), i ∉ t →
      F (insert i t) + F (insert i t)ᶜ = F t + F tᶜ + ∑ k ∈ t, (F {i, k} + F ({i, k} : Finset (Fin 8))ᶜ)) ∧
  (∀ i j : Fin 8, F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ ≤ F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ) ∧
  F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ = -18 ∧
  (∀ i j : Fin 8, i ≠ j → ∀ s : Finset (Fin 8), s.card = 2 → i ∉ s → j ∉ s →
      (3 : ℤ) ∣ (F (insert i (insert j s)) - F (insert j s) - F (insert i s) + F s) -
        (F (insert i (insert j ∅)) - F (insert j ∅) - F (insert i ∅) + F ∅) -
        ∑ k ∈ s, ((F (insert i (insert j {k})) - F (insert j {k}) - F (insert i {k}) + F {k}) -
          (F (insert i (insert j ∅)) - F (insert j ∅) - F (insert i ∅) + F ∅))) ∧
  (∀ i j : Fin 8, i ≠ j →
      (3 : ℤ) ∣ (F {i, j} - 1) + ∑ k ∈ ({i, j} : Finset (Fin 8))ᶜ, (F {i, j, k} - 1))

/-- relabelled `F` -/
def rl (σ : Equiv.Perm (Fin 8)) (F : Finset (Fin 8) → ℤ) : Finset (Fin 8) → ℤ :=
  fun s => F (s.map σ.toEmbedding)

theorem map_compl' (σ : Equiv.Perm (Fin 8)) (s : Finset (Fin 8)) :
    (sᶜ).map σ.toEmbedding = (s.map σ.toEmbedding)ᶜ := by
  ext x; simp [Finset.mem_map_equiv]

theorem core_map (σ : Equiv.Perm (Fin 8)) (h0 : σ 0 = 0) (h1 : σ 1 = 1) (F : Finset (Fin 8) → ℤ)
    (hc : Core F) : Core (rl σ F) := by
  obtain ⟨hdvd, he, hu, hQi, hsing, htab, hQ8, hmin, h18, hD, hH13⟩ := hc
  have nm : ∀ (i : Fin 8) (t : Finset (Fin 8)), i ∉ t → σ i ∉ t.map σ.toEmbedding := by
    intro i t h; simpa [Finset.mem_map_equiv] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; simp only [rl]; rw [← Finset.card_map σ.toEmbedding]; exact hdvd _
  · simpa [rl] using he
  · simp only [rl, Finset.map_univ_equiv]; exact hu
  · intro i; simp only [rl, map_compl', Finset.map_singleton, Equiv.coe_toEmbedding]; exact hQi (σ i)
  · intro i; simp only [rl, Finset.map_singleton, Equiv.coe_toEmbedding]; exact hsing (σ i)
  · intro i j hij
    simp only [rl, map_compl', Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    exact htab (σ i) (σ j) (σ.injective.ne hij)
  · intro i t hit
    simp only [rl, map_compl', Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    rw [hQ8 (σ i) _ (nm i t hit), Finset.sum_map]
    rfl
  · intro i j
    simp only [rl, map_compl', Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding, h0, h1]
    exact hmin _ _
  · simp only [rl, map_compl', Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding, h0, h1]
    exact h18
  · intro i j hij s hs his hjs
    have := hD (σ i) (σ j) (σ.injective.ne hij) (s.map σ.toEmbedding) (by rw [Finset.card_map]; exact hs)
      (nm i s his) (nm j s hjs)
    rw [Finset.sum_map] at this
    simpa only [rl, Finset.map_insert, Finset.map_singleton, Finset.map_empty, Equiv.coe_toEmbedding] using this
  · intro i j hij
    have := hH13 (σ i) (σ j) (σ.injective.ne hij)
    rw [show ({σ i, σ j} : Finset (Fin 8))ᶜ = (({i, j} : Finset (Fin 8))ᶜ).map σ.toEmbedding by
      rw [map_compl']; simp [Finset.map_insert], Finset.sum_map] at this
    simpa only [rl, Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using this

/-! ### graphs on {2..7} -/

/-- the non-9-divisible relation -/
abbrev ND (F : Finset (Fin 8) → ℤ) (i j : Fin 8) : Prop := ¬ (9 : ℤ) ∣ F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ

theorem nd_rl (σ : Equiv.Perm (Fin 8)) (F : Finset (Fin 8) → ℤ) (i j : Fin 8) :
    ND (rl σ F) i j ↔ ND F (σ i) (σ j) := by
  simp only [ND, rl, map_compl', Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]

def Af (F : Finset (Fin 8) → ℤ) (i : Fin 8) : Finset (Fin 8) :=
  (Finset.univ.erase i).filter fun j => ¬ (9 : ℤ) ∣ F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ

def off : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 12
  | 6 => 14
  | _ => 0

/-- index of the pair {i, j} ⊆ {2..7} in the 15-list (2,3), (2,4), …, (6,7) -/
def pidx (i j : Nat) : Nat := if i < j then off i + (j - i - 1) else off j + (i - j - 1)

/-- graph on Fin 8 given by a 15-list of edges inside {2..7} -/
def gx (xs : List Bool) (i j : Fin 8) : Bool :=
  decide (2 ≤ i.val) && decide (2 ≤ j.val) && (i != j) && xs.getD (pidx i.val j.val) false

def pf (p : List Nat) (i : Fin 8) : Fin 8 := ⟨p.getD i.val 0 % 8, Nat.mod_lt _ (by decide)⟩

/-- `p` maps the graph `G` onto the graph `xs` -/
def okM (p : List Nat) (xs G : List Bool) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j => gx xs (pf p i) (pf p j) == gx G i j

/-- canonical pin pattern: `A` is the vertex adjacent (non-9-divisible) to all of {2..7}, `G` the graph there -/
def pat (A : Fin 8) (G : Fin 8 → Fin 8 → Bool) (i j : Fin 8) : Bool :=
  if j.val < 2 then false else if i.val < 2 then i == A else G i j

def HEXL : List Bool := [true, false, false, false, true, true, false, false, false, true, false, false, true, false, true]
def TRIL : List Bool := [true, true, false, false, false, true, false, false, false, false, false, false, true, true, true]

/-- one relabelling per 2-regular graph on {2..7} (60 hexagons, 10 two-triangle graphs): `p` maps the
  canonical graph onto it -/
def PL : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7],
  [0, 1, 2, 3, 4, 5, 7, 6],
  [0, 1, 2, 3, 4, 6, 5, 7],
  [0, 1, 2, 3, 4, 6, 7, 5],
  [0, 1, 2, 3, 4, 7, 5, 6],
  [0, 1, 2, 3, 4, 7, 6, 5],
  [0, 1, 2, 3, 5, 4, 6, 7],
  [0, 1, 2, 3, 5, 4, 7, 6],
  [0, 1, 2, 3, 5, 6, 4, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 1, 2, 3, 5, 7, 4, 6],
  [0, 1, 2, 3, 5, 7, 6, 4],
  [0, 1, 2, 3, 6, 4, 5, 7],
  [0, 1, 2, 3, 6, 4, 7, 5],
  [0, 1, 2, 3, 6, 5, 4, 7],
  [0, 1, 2, 3, 6, 5, 7, 4],
  [0, 1, 2, 3, 6, 7, 4, 5],
  [0, 1, 2, 3, 6, 7, 5, 4],
  [0, 1, 2, 3, 7, 4, 5, 6],
  [0, 1, 2, 3, 7, 4, 6, 5],
  [0, 1, 2, 3, 7, 5, 4, 6],
  [0, 1, 2, 3, 7, 5, 6, 4],
  [0, 1, 2, 3, 7, 6, 4, 5],
  [0, 1, 2, 3, 7, 6, 5, 4],
  [0, 1, 2, 4, 3, 5, 6, 7],
  [0, 1, 2, 4, 3, 5, 7, 6],
  [0, 1, 2, 4, 3, 6, 5, 7],
  [0, 1, 2, 4, 3, 6, 7, 5],
  [0, 1, 2, 4, 3, 7, 5, 6],
  [0, 1, 2, 4, 3, 7, 6, 5],
  [0, 1, 2, 4, 5, 3, 6, 7],
  [0, 1, 2, 4, 5, 3, 7, 6],
  [0, 1, 2, 4, 5, 6, 3, 7],
  [0, 1, 2, 4, 5, 7, 3, 6],
  [0, 1, 2, 4, 6, 3, 5, 7],
  [0, 1, 2, 4, 6, 3, 7, 5],
  [0, 1, 2, 4, 6, 5, 3, 7],
  [0, 1, 2, 4, 6, 7, 3, 5],
  [0, 1, 2, 4, 7, 3, 5, 6],
  [0, 1, 2, 4, 7, 3, 6, 5],
  [0, 1, 2, 4, 7, 5, 3, 6],
  [0, 1, 2, 4, 7, 6, 3, 5],
  [0, 1, 2, 5, 3, 4, 6, 7],
  [0, 1, 2, 5, 3, 4, 7, 6],
  [0, 1, 2, 5, 3, 6, 4, 7],
  [0, 1, 2, 5, 3, 7, 4, 6],
  [0, 1, 2, 5, 4, 3, 6, 7],
  [0, 1, 2, 5, 4, 3, 7, 6],
  [0, 1, 2, 5, 4, 6, 3, 7],
  [0, 1, 2, 5, 4, 7, 3, 6],
  [0, 1, 2, 5, 6, 3, 4, 7],
  [0, 1, 2, 5, 6, 4, 3, 7],
  [0, 1, 2, 5, 7, 3, 4, 6],
  [0, 1, 2, 5, 7, 4, 3, 6],
  [0, 1, 2, 6, 3, 4, 5, 7],
  [0, 1, 2, 6, 3, 5, 4, 7],
  [0, 1, 2, 6, 4, 3, 5, 7],
  [0, 1, 2, 6, 4, 5, 3, 7],
  [0, 1, 2, 6, 5, 3, 4, 7],
  [0, 1, 2, 6, 5, 4, 3, 7],
  [0, 1, 2, 3, 4, 5, 6, 7],
  [0, 1, 2, 3, 5, 4, 6, 7],
  [0, 1, 2, 3, 6, 4, 5, 7],
  [0, 1, 2, 3, 7, 4, 5, 6],
  [0, 1, 2, 4, 5, 3, 6, 7],
  [0, 1, 2, 4, 6, 3, 5, 7],
  [0, 1, 2, 4, 7, 3, 5, 6],
  [0, 1, 2, 5, 6, 3, 4, 7],
  [0, 1, 2, 5, 7, 3, 4, 6],
  [0, 1, 2, 6, 7, 3, 4, 5]]

/-- every 2-regular graph on {2..7} is a relabelling (by a member of `PL`) of HEX or TRI -/
theorem canonB : ∀ x23 x24 x25 x26 x27 x34 x35 x36 x37 x45 x46 x47 x56 x57 x67 : Bool,
    (x23.toNat + (x24.toNat + (x25.toNat + (x26.toNat + x27.toNat))) : Nat) = 2 →
    (x23.toNat + (x34.toNat + (x35.toNat + (x36.toNat + x37.toNat))) : Nat) = 2 →
    (x24.toNat + (x34.toNat + (x45.toNat + (x46.toNat + x47.toNat))) : Nat) = 2 →
    (x25.toNat + (x35.toNat + (x45.toNat + (x56.toNat + x57.toNat))) : Nat) = 2 →
    (x26.toNat + (x36.toNat + (x46.toNat + (x56.toNat + x67.toNat))) : Nat) = 2 →
    (x27.toNat + (x37.toNat + (x47.toNat + (x57.toNat + x67.toNat))) : Nat) = 2 →
    PL.any (fun p => okM p [x23, x24, x25, x26, x27, x34, x35, x36, x37, x45, x46, x47, x56, x57, x67] HEXL || okM p [x23, x24, x25, x26, x27, x34, x35, x36, x37, x45, x46, x47, x56, x57, x67] TRIL) = true := by
  decide +kernel

theorem deg2 (F : Finset (Fin 8) → ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {2, b} + F ({2, b} : Finset (Fin 8))ᶜ) (hc : ((Af F 2).erase a).card = 2) :
    ((if ¬ (9 : ℤ) ∣ F {2, 3} + F ({2, 3} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {2, 4} + F ({2, 4} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {2, 5} + F ({2, 5} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {2, 6} + F ({2, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {2, 7} + F ({2, 7} : Finset (Fin 8))ᶜ then 1 else 0))))) : Nat) = 2 := by
  have hS : (Af F 2).erase a = ({3, 4, 5, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {2, j} + F ({2, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Af, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  exact hc

theorem deg3 (F : Finset (Fin 8) → ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {3, b} + F ({3, b} : Finset (Fin 8))ᶜ) (hc : ((Af F 3).erase a).card = 2) :
    ((if ¬ (9 : ℤ) ∣ F {2, 3} + F ({2, 3} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 4} + F ({3, 4} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 5} + F ({3, 5} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 6} + F ({3, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 7} + F ({3, 7} : Finset (Fin 8))ᶜ then 1 else 0))))) : Nat) = 2 := by
  have hS : (Af F 3).erase a = ({2, 4, 5, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {3, j} + F ({3, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Af, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({4, 5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  simp only [Finset.pair_comm (3 : Fin 8) 2] at hc
  exact hc

theorem deg4 (F : Finset (Fin 8) → ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {4, b} + F ({4, b} : Finset (Fin 8))ᶜ) (hc : ((Af F 4).erase a).card = 2) :
    ((if ¬ (9 : ℤ) ∣ F {2, 4} + F ({2, 4} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 4} + F ({3, 4} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {4, 5} + F ({4, 5} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {4, 6} + F ({4, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {4, 7} + F ({4, 7} : Finset (Fin 8))ᶜ then 1 else 0))))) : Nat) = 2 := by
  have hS : (Af F 4).erase a = ({2, 3, 5, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {4, j} + F ({4, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Af, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({5, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  simp only [Finset.pair_comm (4 : Fin 8) 2, Finset.pair_comm (4 : Fin 8) 3] at hc
  exact hc

theorem deg5 (F : Finset (Fin 8) → ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {5, b} + F ({5, b} : Finset (Fin 8))ᶜ) (hc : ((Af F 5).erase a).card = 2) :
    ((if ¬ (9 : ℤ) ∣ F {2, 5} + F ({2, 5} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 5} + F ({3, 5} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {4, 5} + F ({4, 5} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {5, 6} + F ({5, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {5, 7} + F ({5, 7} : Finset (Fin 8))ᶜ then 1 else 0))))) : Nat) = 2 := by
  have hS : (Af F 5).erase a = ({2, 3, 4, 6, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {5, j} + F ({5, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Af, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (6 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  simp only [Finset.pair_comm (5 : Fin 8) 2, Finset.pair_comm (5 : Fin 8) 3, Finset.pair_comm (5 : Fin 8) 4] at hc
  exact hc

theorem deg6 (F : Finset (Fin 8) → ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {6, b} + F ({6, b} : Finset (Fin 8))ᶜ) (hc : ((Af F 6).erase a).card = 2) :
    ((if ¬ (9 : ℤ) ∣ F {2, 6} + F ({2, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 6} + F ({3, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {4, 6} + F ({4, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {5, 6} + F ({5, 6} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {6, 7} + F ({6, 7} : Finset (Fin 8))ᶜ then 1 else 0))))) : Nat) = 2 := by
  have hS : (Af F 6).erase a = ({2, 3, 4, 5, 7} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {6, j} + F ({6, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Af, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4, 5, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 5, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 7} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({7} : Finset (Fin 8))), Finset.sum_singleton] at hc
  simp only [Finset.pair_comm (6 : Fin 8) 2, Finset.pair_comm (6 : Fin 8) 3, Finset.pair_comm (6 : Fin 8) 4, Finset.pair_comm (6 : Fin 8) 5] at hc
  exact hc

theorem deg7 (F : Finset (Fin 8) → ℤ) (a b : Fin 8) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (hPb : (9 : ℤ) ∣ F {7, b} + F ({7, b} : Finset (Fin 8))ᶜ) (hc : ((Af F 7).erase a).card = 2) :
    ((if ¬ (9 : ℤ) ∣ F {2, 7} + F ({2, 7} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {3, 7} + F ({3, 7} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {4, 7} + F ({4, 7} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {5, 7} + F ({5, 7} : Finset (Fin 8))ᶜ then 1 else 0) + ((if ¬ (9 : ℤ) ∣ F {6, 7} + F ({6, 7} : Finset (Fin 8))ᶜ then 1 else 0))))) : Nat) = 2 := by
  have hS : (Af F 7).erase a = ({2, 3, 4, 5, 6} : Finset (Fin 8)).filter
      (fun j => ¬ (9 : ℤ) ∣ F {7, j} + F ({7, j} : Finset (Fin 8))ᶜ) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · ext j
      fin_cases j <;> simp_all [Af, Finset.mem_erase, Finset.mem_filter]
  rw [hS, Finset.card_filter] at hc
  rw [Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({3, 4, 5, 6} : Finset (Fin 8))), Finset.sum_insert (by decide : (3 : Fin 8) ∉ ({4, 5, 6} : Finset (Fin 8))), Finset.sum_insert (by decide : (4 : Fin 8) ∉ ({5, 6} : Finset (Fin 8))), Finset.sum_insert (by decide : (5 : Fin 8) ∉ ({6} : Finset (Fin 8))), Finset.sum_singleton] at hc
  simp only [Finset.pair_comm (7 : Fin 8) 2, Finset.pair_comm (7 : Fin 8) 3, Finset.pair_comm (7 : Fin 8) 4, Finset.pair_comm (7 : Fin 8) 5, Finset.pair_comm (7 : Fin 8) 6] at hc
  exact hc

def HEX : Fin 8 → Fin 8 → Bool := gx HEXL
def TRI : Fin 8 → Fin 8 → Bool := gx TRIL

theorem pl_ok : ∀ p ∈ PL, (∀ i j : Fin 8, pf p i = pf p j → i = j) ∧ pf p 0 = 0 ∧ pf p 1 = 1 ∧
    (∀ i : Fin 8, 2 ≤ i.val → 2 ≤ (pf p i).val) := by
  decide +kernel


theorem tn (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem nd_symm (F : Finset (Fin 8) → ℤ) (i j : Fin 8) : ND F i j ↔ ND F j i := by
  unfold ND; rw [Finset.pair_comm]

def xsOf (F : Finset (Fin 8) → ℤ) : List Bool :=
  [decide (ND F 2 3), decide (ND F 2 4), decide (ND F 2 5), decide (ND F 2 6), decide (ND F 2 7),
   decide (ND F 3 4), decide (ND F 3 5), decide (ND F 3 6), decide (ND F 3 7), decide (ND F 4 5),
   decide (ND F 4 6), decide (ND F 4 7), decide (ND F 5 6), decide (ND F 5 7), decide (ND F 6 7)]

theorem gx_sym (xs : List Bool) (u v : Fin 8) : gx xs u v = gx xs v u := by
  fin_cases u <;> fin_cases v <;> rfl

theorem gx_xs (F : Finset (Fin 8) → ℤ) (u v : Fin 8) (hu : 2 ≤ u.val) (hv : 2 ≤ v.val) (huv : u ≠ v) :
    gx (xsOf F) u v = true ↔ ND F u v := by
  wlog h : u < v generalizing u v
  · have h' : v < u := lt_of_le_of_ne (not_lt.mp h) (Ne.symm huv)
    rw [gx_sym, nd_symm]; exact this v u hv hu (Ne.symm huv) h'
  fin_cases u <;> fin_cases v <;>
    first | exact decide_eq_true_iff | (exfalso; revert hu hv h huv; decide)

theorem key (F : Finset (Fin 8) → ℤ) (A B : Fin 8) (hAB : (A = 0 ∧ B = 1) ∨ (A = 1 ∧ B = 0))
    (hnda : ∀ j : Fin 8, 2 ≤ j.val → ND F A j) (hdivb : ∀ j : Fin 8, 2 ≤ j.val → ¬ ND F B j)
    (h01 : ¬ ND F 0 1) (p : List Nat) (hpl : p ∈ PL) (Gl : List Bool) (hm : okM p (xsOf F) Gl = true) :
    ∀ i j : Fin 8, i < j → (ND F (pf p i) (pf p j) ↔ pat A (gx Gl) i j = true) := by
  obtain ⟨hinj, hp0, hp1, hp2⟩ := pl_ok p hpl
  simp only [okM, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hm
  intro i j hij
  have hij' : i.val < j.val := hij
  by_cases hj : j.val < 2
  · have hi0 : i = 0 := Fin.ext (by simp; omega)
    have hj1 : j = 1 := Fin.ext (by simp; omega)
    subst hi0 hj1
    rw [hp0, hp1]
    exact iff_of_false h01 (by simp [pat])
  by_cases hi : i.val < 2
  · have hpat : pat A (gx Gl) i j = (i == A) := by simp [pat, hj, hi]
    rw [hpat]
    have hj2 := hp2 j (by omega)
    have hpi : pf p i = i := by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
      · rw [show i = 0 from Fin.ext h]; exact hp0
      · rw [show i = 1 from Fin.ext h]; exact hp1
    rw [hpi]
    by_cases hiA : i = A
    · subst hiA; exact iff_of_true (hnda _ hj2) (by simp)
    · have hiB : i = B := by
        rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Fin.ext (by have := Fin.val_ne_of_ne hiA; simp at this ⊢; omega)
        · exact Fin.ext (by have := Fin.val_ne_of_ne hiA; simp at this ⊢; omega)
      subst hiB
      exact iff_of_false (hdivb _ hj2) (by simpa using hiA)
  · have hpat : pat A (gx Gl) i j = gx Gl i j := by simp [pat, hj, hi]
    rw [hpat, ← hm i j]
    exact (gx_xs F (pf p i) (pf p j) (hp2 i (by omega)) (hp2 j (by omega))
      (fun h => absurd (hinj i j h) (ne_of_lt hij))).symm

/-- `P` is invariant under relabelling {2..7} -/
def Inv (P : (Finset (Fin 8) → ℤ) → Prop) : Prop :=
  ∀ σ : Equiv.Perm (Fin 8), σ 0 = 0 → σ 1 = 1 → ∀ F, P F → P (rl σ F)

theorem inv_true : Inv (fun _ => True) := fun _ _ _ _ _ => trivial

/-- the remaining hypotheses of the unit statements (row sums, N = 12): not used by the cube certificate -/
def Extra (F : Finset (Fin 8) → ℤ) : Prop :=
  (∀ i : Fin 8, (∑ j ∈ Finset.univ.erase i, (F {i, j} + F ({i, j} : Finset (Fin 8))ᶜ)) = 0) ∧
  (Finset.univ.filter (fun s : Finset (Fin 8) => s.card = 2 ∧ ¬ (9 : ℤ) ∣ F s + F sᶜ)).card = 12

theorem inv_extra : Inv Extra := by
  intro σ _ _ F ⟨hrow, hN⟩
  have mm : ∀ t : Finset (Fin 8), (t.map σ.symm.toEmbedding).map σ.toEmbedding = t := by
    intro t; ext x; simp [Finset.mem_map_equiv]
  have mm' : ∀ t : Finset (Fin 8), (t.map σ.toEmbedding).map σ.symm.toEmbedding = t := by
    intro t; ext x; simp [Finset.mem_map_equiv]
  refine ⟨?_, ?_⟩
  · intro i
    have := hrow (σ i)
    rw [show Finset.univ.erase (σ i) = (Finset.univ.erase i).map σ.toEmbedding by
      rw [Finset.map_erase, Finset.map_univ_equiv]; rfl, Finset.sum_map] at this
    simpa only [rl, map_compl', Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using this
  · rw [← hN]
    refine Finset.card_bij' (fun s _ => s.map σ.toEmbedding) (fun s _ => s.map σ.symm.toEmbedding)
      (fun s hs => ?_) (fun s hs => ?_) (fun s _ => mm' s) (fun s _ => mm s)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rl, map_compl', Finset.card_map] at hs ⊢
      exact hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, rl, map_compl', Finset.card_map, mm] at hs ⊢
      exact hs

/-- a canonical case: `A` adjacent to all of {2..7}, graph `G` on {2..7} (`u0` = the unit's `F {0}` literal) -/
def CaseStmt (u0 : ℤ → Prop) (P : (Finset (Fin 8) → ℤ) → Prop) (A : Fin 8) (G : Fin 8 → Fin 8 → Bool) :
    Prop :=
  ∀ F : Finset (Fin 8) → ℤ, Core F → P F → u0 (F {0}) →
    (∀ i j : Fin 8, i < j → (ND F i j ↔ pat A G i j = true)) → False

theorem pin_d {q : Prop} {b : Bool} (h : ¬ q ↔ b = true) (hb : b = false) : q := by
  by_contra hq
  have := h.mp hq
  rw [hb] at this
  exact Bool.false_ne_true this

theorem reduceA (u0 : ℤ → Prop) (P : (Finset (Fin 8) → ℤ) → Prop) (hP : Inv P) (F : Finset (Fin 8) → ℤ)
    (hc : Core F) (hpF : P F) (hu : u0 (F {0})) (A B : Fin 8)
    (hAB : (A = 0 ∧ B = 1) ∨ (A = 1 ∧ B = 0)) (hnda : ∀ j : Fin 8, 2 ≤ j.val → ND F A j)
    (hPb : ∀ v : Fin 8, 2 ≤ v.val → (9 : ℤ) ∣ F {v, B} + F ({v, B} : Finset (Fin 8))ᶜ)
    (hdeg : ∀ v : Fin 8, 2 ≤ v.val → ((Af F v).erase A).card = 2)
    (cH : CaseStmt u0 P A HEX) (cT : CaseStmt u0 P A TRI) : False := by
  have h01 : ¬ ND F 0 1 := by
    have h18 : F {0, 1} + F ({0, 1} : Finset (Fin 8))ᶜ = -18 := hc.2.2.2.2.2.2.2.2.1
    simp only [ND, h18]; decide
  have d2 := deg2 F A B hAB (hPb 2 (by decide)) (hdeg 2 (by decide))
  have d3 := deg3 F A B hAB (hPb 3 (by decide)) (hdeg 3 (by decide))
  have d4 := deg4 F A B hAB (hPb 4 (by decide)) (hdeg 4 (by decide))
  have d5 := deg5 F A B hAB (hPb 5 (by decide)) (hdeg 5 (by decide))
  have d6 := deg6 F A B hAB (hPb 6 (by decide)) (hdeg 6 (by decide))
  have d7 := deg7 F A B hAB (hPb 7 (by decide)) (hdeg 7 (by decide))
  simp only [← tn] at d2 d3 d4 d5 d6 d7
  have hx := canonB (decide (ND F 2 3)) (decide (ND F 2 4)) (decide (ND F 2 5)) (decide (ND F 2 6))
    (decide (ND F 2 7)) (decide (ND F 3 4)) (decide (ND F 3 5)) (decide (ND F 3 6)) (decide (ND F 3 7))
    (decide (ND F 4 5)) (decide (ND F 4 6)) (decide (ND F 4 7)) (decide (ND F 5 6)) (decide (ND F 5 7))
    (decide (ND F 6 7)) d2 d3 d4 d5 d6 d7
  obtain ⟨p, hpl, hp⟩ := List.any_eq_true.mp hx
  obtain ⟨hinj, hp0, hp1, -⟩ := pl_ok p hpl
  have hinj' : Function.Injective (pf p) := fun i j h => hinj i j h
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective (pf p) ⟨hinj', Finite.surjective_of_injective hinj'⟩
  have hσ : ∀ i, σ i = pf p i := fun _ => rfl
  have hcore := core_map σ (by rw [hσ]; exact hp0) (by rw [hσ]; exact hp1) F hc
  have hpF' := hP σ (by rw [hσ]; exact hp0) (by rw [hσ]; exact hp1) F hpF
  have hu' : u0 (rl σ F {0}) := by
    simp only [rl, Finset.map_singleton, Equiv.coe_toEmbedding, hσ, hp0]; exact hu
  have hdivb : ∀ j : Fin 8, 2 ≤ j.val → ¬ ND F B j := fun j hj => by
    rw [nd_symm]; exact not_not.mpr (hPb j hj)
  simp only [Bool.or_eq_true] at hp
  rcases hp with hH | hT
  · exact cH (rl σ F) hcore hpF' hu' fun i j hij => by
      rw [nd_rl, hσ, hσ]; exact key F A B hAB hnda hdivb h01 p hpl HEXL hH i j hij
  · exact cT (rl σ F) hcore hpF' hu' fun i j hij => by
      rw [nd_rl, hσ, hσ]; exact key F A B hAB hnda hdivb h01 p hpl TRIL hT i j hij

/-- an FQ unit with the A-structure follows from its 4 canonical cases -/
theorem reduce (u0 : ℤ → Prop) (P : (Finset (Fin 8) → ℤ) → Prop) (hP : Inv P) (F : Finset (Fin 8) → ℤ)
    (hc : Core F) (hpF : P F) (hu : u0 (F {0}))
    (hA : ∃ a b : Fin 8, a ≠ b ∧ (Af F a).card = 6 ∧ (Af F b).card = 0 ∧
      Af F a = (Finset.univ.erase a).erase b ∧
      (∀ i, i ≠ a → i ≠ b → (Af F i).card = 3 ∧ a ∈ Af F i ∧ ((Af F i).erase a).card = 2) ∧
      (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1))
    (c0H : CaseStmt u0 P 0 HEX) (c0T : CaseStmt u0 P 0 TRI) (c1H : CaseStmt u0 P 1 HEX)
    (c1T : CaseStmt u0 P 1 TRI) : False := by
  obtain ⟨a, b, hne, -, h0, hAa, hi, ha, hb⟩ := hA
  have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · left; exact ⟨rfl, rfl⟩
    · right; exact ⟨rfl, rfl⟩
    · exact absurd rfl hne
  have hdivb : ∀ j, j ≠ b → (9 : ℤ) ∣ F {b, j} + F ({b, j} : Finset (Fin 8))ᶜ := by
    intro j hj
    have := Finset.card_eq_zero.mp h0
    unfold Af at this
    rw [Finset.filter_eq_empty_iff] at this
    have := this (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    simpa using this
  have hnda : ∀ j, j ≠ a → j ≠ b → ND F a j := by
    intro j hja hjb
    have hm : j ∈ Af F a := by
      rw [hAa]; simp [hja, hjb]
    unfold Af at hm
    exact (Finset.mem_filter.mp hm).2
  have hv : ∀ v : Fin 8, 2 ≤ v.val → v ≠ a ∧ v ≠ b := by
    intro v hv
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp at hv
  have hdeg : ∀ v : Fin 8, 2 ≤ v.val → ((Af F v).erase a).card = 2 :=
    fun v h => (hi v (hv v h).1 (hv v h).2).2.2
  have hPb : ∀ v : Fin 8, 2 ≤ v.val → (9 : ℤ) ∣ F {v, b} + F ({v, b} : Finset (Fin 8))ᶜ := fun v h => by
    rw [Finset.pair_comm]; exact hdivb v (hv v h).2
  have hnda' : ∀ j : Fin 8, 2 ≤ j.val → ND F a j := fun j h => hnda j (hv j h).1 (hv j h).2
  rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reduceA u0 P hP F hc hpF hu 0 1 (Or.inl ⟨rfl, rfl⟩) hnda' hPb hdeg c0H c0T
  · exact reduceA u0 P hP F hc hpF hu 1 0 (Or.inr ⟨rfl, rfl⟩) hnda' hPb hdeg c1H c1T

theorem case_weaken (u0 : ℤ → Prop) (P : (Finset (Fin 8) → ℤ) → Prop) (A : Fin 8) (G : Fin 8 → Fin 8 → Bool)
    (h : CaseStmt u0 (fun _ => True) A G) : CaseStmt u0 P A G :=
  fun F hc _ hu hp => h F hc trivial hu hp

end S6

theorem S6.unit_eq_of_cases (c0 : S6.CaseStmt S6.Ueq (fun _ => True) 0 S6.HEX) (c1 : S6.CaseStmt S6.Ueq (fun _ => True) 0 S6.TRI) (c2 : S6.CaseStmt S6.Ueq (fun _ => True) 1 S6.HEX) (c3 : S6.CaseStmt S6.Ueq (fun _ => True) 1 S6.TRI) :
let V := Finset (Fin 8)
∀ F : V → ℤ, (F {0} = 1) →
let Q := fun s : V => F s + F sᶜ
let N := (Finset.univ.filter (fun s : V => s.card = 2 ∧ ¬ (9:ℤ) ∣ Q s)).card
F ∅ = 1 → F Finset.univ = -1 →
(∀ s, F s ∣ (2:ℤ)^s.card) →
(∀ i : Fin 8, Q {i} = 0) →
(∀ i : Fin 8, F {i} = 1 ∨ F {i} = -2) →
(∀ i j : Fin 8, i ≠ j → (F {i,j},Q {i,j}) ∈
  ({(-1,-33),(-2,-18),(-4,-6),(2,-6),(-2,0),(1,0),(4,0),
    (-1,3),(2,3),(1,9),(-4,12),(4,36)} : Finset (ℤ × ℤ))) →
(∀ i : Fin 8, (∑ j ∈ Finset.univ.erase i, Q {i,j}) = 0) →
(∀ i : Fin 8, ∀ t : V, i ∉ t → Q (insert i t) = Q t + ∑ k ∈ t, Q {i,k}) →
(∀ i j : Fin 8, Q {0,1} ≤ Q {i,j}) →
Q {0,1} = -18 →
N = 12 →
let A := fun i : Fin 8 => (Finset.univ.erase i).filter fun j => ¬ (9:ℤ) ∣ Q {i,j}
let D := fun (i j : Fin 8) (s : V) =>
  F (insert i (insert j s)) - F (insert j s) - F (insert i s) + F s
(∀ i j : Fin 8, i ≠ j → ∀ s : V, s.card = 2 → i ∉ s → j ∉ s →
  (3:ℤ) ∣ D i j s - D i j ∅ - ∑ k ∈ s, (D i j {k} - D i j ∅)) →
(∀ i j : Fin 8, i ≠ j →
  (3:ℤ) ∣ (F {i,j}-1) + ∑ k ∈ ({i,j}:V)ᶜ, (F {i,j,k}-1)) →
(∃ a b : Fin 8, a ≠ b ∧ (A a).card = 6 ∧ (A b).card = 0 ∧
  A a = (Finset.univ.erase a).erase b ∧
  (∀ i, i ≠ a → i ≠ b → (A i).card = 3 ∧ a ∈ A i ∧ ((A i).erase a).card = 2) ∧
  (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1)) → False := by
  intro V F hu Q N h0 hU hdvd hQi hsing htab hrow hQ8 hmin h18 hN A D hD hH13 hA
  exact S6.reduce S6.Ueq (fun _ => True) S6.inv_true F ⟨hdvd, h0, hU, hQi, hsing, htab, hQ8, hmin, h18, hD, hH13⟩
    trivial hu hA c0 c1 c2 c3

#print axioms S6.unit_eq_of_cases

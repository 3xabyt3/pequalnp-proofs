import PEqualNP.Outside.L_meta_45600
namespace PEqualNP.Outside.V_meta_79764__k14
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_45600

def F : (Fin 6 → Bool) → Bool := fun x => (18368752316611881096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem F_target : ∀ x : Fin 6 → Bool, F x = target x := by
  intro x
  simp only [F, target, tableIndex]
  norm_num

theorem mono13 (M : List (ℕ × ℕ)) (hM : mFull M = true)
    (hchk : ∀ p ∈ M, BinarySearch.chk [] (pr cut3 0) 0 13 0 p.1 p.2 = false)
    {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 0 S) : False :=
  BinarySearch.rejectMinimum (Q := pr cut3 0) (Z := 0) (L := 14) pOk0cut3 (by decide) (by decide)
    (fun e he => HasGrade.of_imp (bounds3 e (List.mem_of_mem_filter he))) sw hl iroot M hM hchk

theorem lower (M : List (ℕ × ℕ)) (hM : mFull M = true)
    (hchk : ∀ p ∈ M, BinarySearch.chk [] (pr cut3 0) 0 13 0 p.1 p.2 = false)
    (t : ℕ) (h : HasCircuitSize 6 F t) : 14 ≤ t := by
  obtain ⟨⟨gates, o⟩, fits, size, computes⟩ := h
  by_contra hlt
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  have hf : ∀ y : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y :=
    fun y => ((computes y).trans (F_target y)).trans (f_target y).symm
  have hsol := bridge ⟨gates, o⟩ fits hf
  rw [hsz] at hsol
  rcases Nat.lt_or_ge gates.length 13 with h13 | h13
  · exact iroot gates.length h13 hsol
  · have heq : gates.length = 13 := by omega
    rw [heq] at hsol
    obtain ⟨k, hk, t', S, hS, hl, hlow⟩ := minimumInputLive (Z := 0) (by decide +kernel) (by decide +kernel) hsol
    rcases Nat.lt_or_ge k 13 with hk13 | hk13
    · exact iroot k hk13 (hl.sol.mono le_rfl (fun x hx => Or.inl (hS hx)))
    · have hk' : k = 13 := by omega
      subst hk'
      rcases Nat.eq_zero_or_pos t' with h0 | hpos
      · subst h0
        exact mono13 M hM hchk hS hl
      · exact iroot_pos hpos (fun x hx => Or.inl (hS hx)) hl

theorem upper : HasCircuitSize 6 F 14 :=
  ⟨witness, fun g hg => ⟨by
      have := (witness_mono g hg).1
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h), (witness_mono g hg).2⟩, by decide, fun x => (witness_eval x).trans (F_target x).symm⟩

theorem value (M : List (ℕ × ℕ)) (hM : mFull M = true)
    (hchk : ∀ p ∈ M, BinarySearch.chk [] (pr cut3 0) 0 13 0 p.1 p.2 = false) :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752316611881096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
    ∀ t, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752316611881096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨upper, lower M hM hchk⟩
end PEqualNP.Outside.V_meta_79764__k14

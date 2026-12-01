import PEqualNP.Outside.L_meta_45600
namespace PEqualNP.Outside.A_meta_79764
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_45600

theorem emB (b : Bool) : true = (b || !b) := by cases b <;> rfl
theorem chkOfParts (P2 : Bool → ℕ → ℕ → Bool) (H : ℕ)
    (hA : BinarySearch.binaryCheck2 rkDef (fun _ => true) true P2 [] (pr cut3 0) 0 13 0 H 1 = false)
    (hB : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => !(P2 d x y)) [] (pr cut3 0) 0 13 0 H 1 = false) :
    BinarySearch.chk [] (pr cut3 0) 0 13 0 H 1 = false :=
  ((BinarySearch.binaryCheck_all [] (pr cut3 0) 0 13 0 H 1).symm.trans
    ((BinarySearch.binaryCheck2_all rkDef (fun _ => true) [] (pr cut3 0) 0 12 0 H 1).symm.trans
      (BinarySearch.bc2Join (M := true) (M1 := true) (M2 := false) (U := fun _ _ _ => true) rfl (fun d x y => emB (P2 d x y)) hA hB)))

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


def caseM : List (ℕ × ℕ) := [(13152496021467, 1), (2 ^ 32, 1), (2 ^ 16, 1), (2 ^ 35, 1), (2 ^ 42, 1), (2 ^ 29, 1), (2 ^ 2, 1), (2 ^ 21, 1), (2 ^ 28, 1), (2 ^ 15, 1), (2 ^ 5, 1), (2 ^ 12, 1), (2 ^ 44, 1), (2 ^ 31, 1), (2 ^ 18, 1), (2 ^ 25, 1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caseM_full : mFull caseM = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem light : BinarySearch.chk [] (pr cut3 0) 0 13 0 13152496021467 1 = false := by decide +kernel
theorem value_of_cases
    (h1 : (BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 445830))) || (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 853966))) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 354147))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 114961)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false))
    (h2 : (BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun _ x y => !(((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 445830))) || (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 853966))) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 354147))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 114961))))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false))
    (h3 : (BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun _ x y => !(((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 16) 1 = false))
    (h4 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 2) 1 = false) ∧ (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 25) 1 = false))
    (h5 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 29) 1 = false) ∧ (BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 16) 1 = false))
    (h6 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 12) 1 = false))
    (h7 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 35) 1 = false))
    (h8 : (BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun _ x y => !(((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 906791) || (Nat.beq (Nat.mod x 1000003) 906791 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 893189) || (Nat.beq (Nat.mod x 1000003) 893189 && Nat.beq (Nat.mod y 1000003) 445830))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 906791) || (Nat.beq (Nat.mod x 1000003) 906791 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 893189) || (Nat.beq (Nat.mod x 1000003) 893189 && Nat.beq (Nat.mod y 1000003) 354147))))) [] (pr cut3 0) 0 13 0 (2 ^ 42) 1 = false))
    (h9 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 5) 1 = false) ∧ (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 18) 1 = false))
    (h10 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false) ∧ (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false))
    (h11 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 31) 1 = false) ∧ (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 44) 1 = false))
    (h12 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 28) 1 = false) ∧ (BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 906791) || (Nat.beq (Nat.mod x 1000003) 906791 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 893189) || (Nat.beq (Nat.mod x 1000003) 893189 && Nat.beq (Nat.mod y 1000003) 445830))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 906791) || (Nat.beq (Nat.mod x 1000003) 906791 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 893189) || (Nat.beq (Nat.mod x 1000003) 893189 && Nat.beq (Nat.mod y 1000003) 354147)))) [] (pr cut3 0) 0 13 0 (2 ^ 42) 1 = false)) :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752316611881096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
    ∀ t, HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752316611881096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t := by
  refine ⟨upper, lower caseM caseM_full ?_⟩
  intro p hp
  simp only [caseM, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact light
  · exact chkOfParts _ _ h1 h2
  · exact chkOfParts _ _ h5.2 h3
  · exact h7
  · exact chkOfParts _ _ h12.2 h8
  · exact h5.1
  · exact h4.1
  · exact h10.1
  · exact h12.1
  · exact h10.2
  · exact h9.1
  · exact h6
  · exact h11.2
  · exact h11.1
  · exact h9.2
  · exact h4.2
end PEqualNP.Outside.A_meta_79764

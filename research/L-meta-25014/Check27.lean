import PEqualNP.Defs
namespace Check27
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def C_ : Circuit := ⟨[⟨.or, [0, 10]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [11, 22]⟩, ⟨.or, [1, 23]⟩, ⟨.or, [21, 24]⟩, ⟨.and, [18, 25]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [20, 30]⟩, ⟨.or, [19, 31]⟩, ⟨.and, [24, 31]⟩, ⟨.or, [5, 33]⟩, ⟨.or, [8, 34]⟩, ⟨.and, [32, 35]⟩, ⟨.or, [29, 36]⟩, ⟨.or, [16, 30]⟩, ⟨.or, [19, 38]⟩, ⟨.or, [35, 39]⟩, ⟨.and, [37, 40]⟩, ⟨.or, [26, 41]⟩], 42⟩
def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2
theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢
theorem main : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (14500150567228511850 : ℕ).testBit (8 * u.val + v.val)) 27 :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩
end Check27

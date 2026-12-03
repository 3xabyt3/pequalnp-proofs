import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Research.UB15_124623

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [9, 2]⟩,
    ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [13, 19]⟩,
    ⟨GateOp.not, [22]⟩, ⟨GateOp.and, [24, 23]⟩, ⟨GateOp.or, [25, 21]⟩], 26⟩

theorem upper15 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1215018550 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

end PEqualNP.Research.UB15_124623

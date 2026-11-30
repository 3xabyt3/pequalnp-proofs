import PEqualNP.Outside.L_meta_45600
namespace Probe
open PEqualNP.Outside.L_meta_45600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem probe : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun _ x y => Nat.beq (Nat.mod (Nat.xor x y) 11) 1 && Nat.beq (Nat.mod (Nat.add x y) 13) 10 && Nat.beq (Nat.mod (Nat.xor x y) 7) 3 && Nat.beq (Nat.mod (Nat.add x y) 5) 2 && Nat.beq (Nat.mod (Nat.xor x y) 3) 2) [] (pr cut3 0) 0 13 0 (2 ^ 29) 1 = false := by decide +kernel
end Probe

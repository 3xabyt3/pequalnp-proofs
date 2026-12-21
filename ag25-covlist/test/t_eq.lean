import Mathlib
namespace CL
def m : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
def RkM : List ℕ := [32471892,31389629,20827928,24895223,7838980,16510772,31973245,23010832,20896148,25032517,25083774,16644861,23844112,30928855,29318949,28833396,25128445,16703313,32358327,22797068,31317364,29081565,24640305,8345364,24038916,33554400,33553439,33522549,24141588,1048437]
end CL
def Sst : Finset (Fin 30) := let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
let T := Finset (Fin 25) × Finset (Fin 30)
let allowed := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let A : T := ({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})
let rows : Finset (Fin 25) := {1,3,7}
let B : T := (rows, Finset.univ.filter fun j => ∀ i ∈ rows, allowed i j)
let S := A.2 ∩ B.2
S
def Rst : Fin 30 → Finset (Fin 25) := let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
let T := Finset (Fin 25) × Finset (Fin 30)
let allowed := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false
let A : T := ({0,1,5,6,13,23},{2,4,7,8,12,19,23,24,28})
let rows : Finset (Fin 25) := {1,3,7}
let B : T := (rows, Finset.univ.filter fun j => ∀ i ∈ rows, allowed i j)
let S := A.2 ∩ B.2
let C := fun X : Finset (Fin 25) => Finset.univ.filter fun j => ∀ i ∈ X, allowed i j
let R := fun k : Fin 30 => Finset.univ.filter fun i : Fin 25 => allowed i k ∧
  ¬(i ∈ A.1 ∧ k ∈ A.2) ∧ ¬(i ∈ B.1 ∧ k ∈ B.2)
R
set_option maxRecDepth 100000
theorem S_eq : Sst = {4, 7, 12, 24, 28} := by decide +kernel
theorem R_eq : ∀ k : Fin 30, Rst k = Finset.univ.filter (fun i : Fin 25 => (CL.RkM.getD k.val 0).testBit i.val = true) := by decide +kernel

import Mathlib

namespace Fee869

def goodB (x : ℕ) : Bool := Nat.beq (x &&& (x - 1)) 0

def covr (r : ℕ) : List (ℕ × ℕ) → ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ) 0 (fun s _ ih => cond (s.1.testBit r) (ih ||| s.2) ih)

def check (sl : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => Bool) true
    (fun d _ ih => and (goodB (d.2 ^^^ (d.2 &&& covr d.1 sl))) ih)

def pick (b Z : ℕ) : List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → ℕ → Bool → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => (List (ℕ × ℕ) → Bool) → ℕ → Bool → Bool)
    (fun k _ _ => k [])
    (fun s _ ih k pP pb =>
      or (and (not (and (Nat.beq s.1 pP) (not pb)))
              (ih (fun l => k ((s.1 + 2 ^ b, s.2 &&& Z) :: l)) s.1 true))
         (ih (fun l => k (s :: l)) s.1 false))

def search (Zf Nf : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool :=
  @Nat.rec (fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → Bool)
    (fun _ _ => true)
    (fun b ih done sl =>
      pick b (Zf b) sl (fun sl' => and (check sl' ((b, Nf b) :: done)) (ih ((b, Nf b) :: done) sl')) 0 true)

def Zs : List ℕ := [1035857787, 1031528183, 989820791, 922673115, 1039104990, 1038022589, 1004396030, 938327991, 532609527]
def Ns : List ℕ := [1300343080, 222533796, 180826404, 1187416456, 744974922, 743892521, 710265962, 644197923, 238479459]

theorem cal : search (fun r => Zs.getD r 0) (fun r => Ns.getD r 0) 9 []
    (List.replicate 6 (0, 2 ^ 30 - 1)) = false := by
  decide +kernel

end Fee869


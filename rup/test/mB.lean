def loopB : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih a => and (Nat.blt a (nat_lit 1000000000)) (ih (Nat.add a (nat_lit 1))))
theorem tB : loopB 64000 0 = true := by decide +kernel

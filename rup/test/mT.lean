-- balanced (divide and conquer) loop: depth log2 n
def loopT : Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool)
    (fun n a => Nat.blt a (nat_lit 1000000000))
    (fun _ ih n a => cond (Nat.ble n (nat_lit 1)) (Nat.blt a (nat_lit 1000000000))
      (and (ih (Nat.div n (nat_lit 2)) a) (ih (Nat.sub n (Nat.div n (nat_lit 2))) (Nat.add a (Nat.div n (nat_lit 2))))))
theorem tT : loopT 20 64000 0 = true := by decide +kernel

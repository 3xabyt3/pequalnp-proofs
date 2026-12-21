set_option profiler true
set_option profiler.threshold 1

def loopA : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun a => a)
    (fun _ ih a => cond (Nat.beq a (nat_lit 1000000000)) (nat_lit 0) (ih (Nat.add a (nat_lit 1))))
theorem tA1 : Nat.beq (loopA 1000 0) 1000 = true := by decide +kernel
theorem tA2 : Nat.beq (loopA 2000 0) 2000 = true := by decide +kernel
theorem tA4 : Nat.beq (loopA 4000 0) 4000 = true := by decide +kernel

-- list-driven loop (structure like `go` over a list)
def loopL : List Nat → Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun a => a)
    (fun x _ ih a => cond (Nat.beq a (nat_lit 1000000000)) (nat_lit 0) (ih (Nat.add a x)))
theorem tL4 : Nat.beq (loopL (List.replicate 4000 1) 0) 4000 = true := by decide +kernel

-- accumulator-free loop: Bool result chain like `go`
def loopB : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih a => and (Nat.blt a (nat_lit 1000000000)) (ih (Nat.add a (nat_lit 1))))
theorem tB1 : loopB 1000 0 = true := by decide +kernel
theorem tB4 : loopB 4000 0 = true := by decide +kernel
theorem tB16 : loopB 16000 0 = true := by decide +kernel

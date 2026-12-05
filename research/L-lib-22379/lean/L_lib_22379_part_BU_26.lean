import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BU_26

abbrev LL : List PEqualNP.Outside.L_meta_131354_aux.St := ((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10))
abbrev FF : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)
abbrev GB : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9 11 s.ls s.pz s.ws)
abbrev GU : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9 10 s.ls s.pz s.ws)

theorem take_split {β : Type} (L : List β) (f : β → Bool) (s c1 c2 : ℕ)
    (h1 : ((L.drop s).take c1).all f = true) (h2 : ((L.drop (s + c1)).take c2).all f = true) :
    ((L.drop s).take (c1 + c2)).all f = true := by
  have h2' : (((L.drop s).drop c1).take c2).all f = true := by rwa [List.drop_drop]
  rw [List.take_add, List.all_append, h1, h2']; rfl

theorem take_split0 {β : Type} (L : List β) (f : β → Bool) (c1 c2 : ℕ)
    (h1 : (L.take c1).all f = true) (h2 : ((L.drop c1).take c2).all f = true) :
    (L.take (c1 + c2)).all f = true := by
  rw [List.take_add, List.all_append, h1, h2]; rfl

theorem one_level (cell target ngoal m60 guard k n : ℕ) (L : List PEqualNP.Outside.L_meta_131354_aux.St)
    (h1 : L.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW target s.ws) = true)
    (hB : (L.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB cell m60 guard (k + 2))).all
      (fun s => !PEqualNP.Outside.L_meta_131354_aux.noptF cell target ngoal m60 guard (k + 2) (n + 1) s.ls s.pz s.ws) = true)
    (hU : (L.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU cell m60 guard (k + 2))).all
      (fun s => !PEqualNP.Outside.L_meta_131354_aux.noptF cell target ngoal m60 guard (k + 2) n s.ls s.pz s.ws) = true) :
    L.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.noptF cell target ngoal m60 guard (k + 3) (n + 1) s.ls s.pz s.ws) = true :=
  PEqualNP.Outside.L_meta_131354_aux.expand_refute cell target ngoal m60 guard k (n + 1) L h1 hB hU

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 26).take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 3).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 6).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b3 : (((KB0.drop 9).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b4 : (((KB0.drop 12).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b5 : (((KB0.drop 15).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b6 : (((KB0.drop 18).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b7 : (((KB0.drop 21).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b8 : (((KB0.drop 24).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b9 : (((KB0.drop 27).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b10 : (((KB0.drop 30).take 3).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b11 : (((KB0.drop 33)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h11 := d0b11
  have h10 : ((KB0.drop 30).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 30 3 d0b10 h11
  have h9 : ((KB0.drop 27).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 27 3 d0b9 h10
  have h8 : ((KB0.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 24 3 d0b8 h9
  have h7 : ((KB0.drop 21).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 21 3 d0b7 h8
  have h6 : ((KB0.drop 18).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 18 3 d0b6 h7
  have h5 : ((KB0.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 15 3 d0b5 h6
  have h4 : ((KB0.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 12 3 d0b4 h5
  have h3 : ((KB0.drop 9).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 9 3 d0b3 h4
  have h2 : ((KB0.drop 6).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 6 3 d0b2 h3
  have h1 : ((KB0.drop 3).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 3 3 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 3 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0.take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u1 : (((KU0.drop 2).take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u2 : (((KU0.drop 4).take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u3 : (((KU0.drop 6)).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := by
  have h3 := d0u3
  have h2 : ((KU0.drop 4).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU0 GU 4 2 d0u2 h3
  have h1 : ((KU0.drop 2).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU0 GU 2 2 d0u1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU0 GU 2 d0u0 h1
theorem piece0 : (((LL.drop 26).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S0 d0g d0B d0U
abbrev S1 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 27).take 1
abbrev KB1 : List PEqualNP.Outside.L_meta_131354_aux.St := S1.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU1 : List PEqualNP.Outside.L_meta_131354_aux.St := S1.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1g : (S1.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b0 : ((KB1.take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b1 : (((KB1.drop 5).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b2 : (((KB1.drop 10).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b3 : (((KB1.drop 15).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b4 : (((KB1.drop 20).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b5 : (((KB1.drop 25).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b6 : (((KB1.drop 30).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b7 : (((KB1.drop 35).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b8 : (((KB1.drop 40).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b9 : (((KB1.drop 45).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b10 : (((KB1.drop 50).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b11 : (((KB1.drop 55).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b12 : (((KB1.drop 60).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b13 : (((KB1.drop 65)).all GB) = true := by decide +kernel
theorem d1B : (KB1.all GB) = true := by
  have h13 := d1b13
  have h12 : ((KB1.drop 60).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 60 5 d1b12 h13
  have h11 : ((KB1.drop 55).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 55 5 d1b11 h12
  have h10 : ((KB1.drop 50).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 50 5 d1b10 h11
  have h9 : ((KB1.drop 45).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 45 5 d1b9 h10
  have h8 : ((KB1.drop 40).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 40 5 d1b8 h9
  have h7 : ((KB1.drop 35).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 35 5 d1b7 h8
  have h6 : ((KB1.drop 30).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 30 5 d1b6 h7
  have h5 : ((KB1.drop 25).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 25 5 d1b5 h6
  have h4 : ((KB1.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 20 5 d1b4 h5
  have h3 : ((KB1.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 15 5 d1b3 h4
  have h2 : ((KB1.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 10 5 d1b2 h3
  have h1 : ((KB1.drop 5).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 5 5 d1b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB1 GB 5 d1b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1u0 : ((KU1.take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1u1 : (((KU1.drop 2).take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1u2 : (((KU1.drop 4)).all GU) = true := by decide +kernel
theorem d1U : (KU1.all GU) = true := by
  have h2 := d1u2
  have h1 : ((KU1.drop 2).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU1 GU 2 2 d1u1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU1 GU 2 d1u0 h1
theorem piece1 : (((LL.drop 27).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S1 d1g d1B d1U
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 28).take 1
abbrev KB2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2g : (S2.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b0 : ((KB2.take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b1 : (((KB2.drop 4).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b2 : (((KB2.drop 8).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b3 : (((KB2.drop 12).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b4 : (((KB2.drop 16).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b5 : (((KB2.drop 20).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b6 : (((KB2.drop 24).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b7 : (((KB2.drop 28).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b8 : (((KB2.drop 32).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b9 : (((KB2.drop 36).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b10 : (((KB2.drop 40).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b11 : (((KB2.drop 44).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b12 : (((KB2.drop 48).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b13 : (((KB2.drop 52).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b14 : (((KB2.drop 56).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b15 : (((KB2.drop 60).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b16 : (((KB2.drop 64).take 4).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b17 : (((KB2.drop 68)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h17 := d2b17
  have h16 : ((KB2.drop 64).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 64 4 d2b16 h17
  have h15 : ((KB2.drop 60).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 60 4 d2b15 h16
  have h14 : ((KB2.drop 56).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 56 4 d2b14 h15
  have h13 : ((KB2.drop 52).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 52 4 d2b13 h14
  have h12 : ((KB2.drop 48).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 48 4 d2b12 h13
  have h11 : ((KB2.drop 44).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 44 4 d2b11 h12
  have h10 : ((KB2.drop 40).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 40 4 d2b10 h11
  have h9 : ((KB2.drop 36).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 36 4 d2b9 h10
  have h8 : ((KB2.drop 32).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 32 4 d2b8 h9
  have h7 : ((KB2.drop 28).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 28 4 d2b7 h8
  have h6 : ((KB2.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 24 4 d2b6 h7
  have h5 : ((KB2.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 20 4 d2b5 h6
  have h4 : ((KB2.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 16 4 d2b4 h5
  have h3 : ((KB2.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 12 4 d2b3 h4
  have h2 : ((KB2.drop 8).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 8 4 d2b2 h3
  have h1 : ((KB2.drop 4).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 4 4 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 4 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2.take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u1 : (((KU2.drop 2).take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u2 : (((KU2.drop 4).take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u3 : (((KU2.drop 6).take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u4 : (((KU2.drop 8)).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := by
  have h4 := d2u4
  have h3 : ((KU2.drop 6).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU2 GU 6 2 d2u3 h4
  have h2 : ((KU2.drop 4).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU2 GU 4 2 d2u2 h3
  have h1 : ((KU2.drop 2).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU2 GU 2 2 d2u1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU2 GU 2 d2u0 h1
theorem piece2 : (((LL.drop 28).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S2 d2g d2B d2U

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 26).take 3).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true := by
  have h2 := piece2
  have h1 : (((LL.drop 27).take 2).all FF) = true := take_split LL FF 27 1 1 piece1 h2
  have h0 : (((LL.drop 26).take 3).all FF) = true := take_split LL FF 26 1 2 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BU_26

theorem PEqualNP.Outside.L_lib_22379_part_BU_26 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 26).take 3).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BU_26.whole

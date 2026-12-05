import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BU_42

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

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 42).take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 10).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 20).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b3 : (((KB0.drop 30).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b4 : (((KB0.drop 40).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b5 : (((KB0.drop 50)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h5 := d0b5
  have h4 : ((KB0.drop 40).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 40 10 d0b4 h5
  have h3 : ((KB0.drop 30).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 30 10 d0b3 h4
  have h2 : ((KB0.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 20 10 d0b2 h3
  have h1 : ((KB0.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 10 10 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 10 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u1 : (((KU0.drop 3)).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := by
  have h1 := d0u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU0 GU 3 d0u0 h1
theorem piece0 : (((LL.drop 42).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S0 d0g d0B d0U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 43).take 1).all FF) = true := by decide +kernel
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 44).take 1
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
theorem d2b7 : (((KB2.drop 28)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h7 := d2b7
  have h6 : ((KB2.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 24 4 d2b6 h7
  have h5 : ((KB2.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 20 4 d2b5 h6
  have h4 : ((KB2.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 16 4 d2b4 h5
  have h3 : ((KB2.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 12 4 d2b3 h4
  have h2 : ((KB2.drop 8).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 8 4 d2b2 h3
  have h1 : ((KB2.drop 4).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 4 4 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 4 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u1 : (((KU2.drop 3).take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u2 : (((KU2.drop 6).take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u3 : (((KU2.drop 9)).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := by
  have h3 := d2u3
  have h2 : ((KU2.drop 6).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU2 GU 6 3 d2u2 h3
  have h1 : ((KU2.drop 3).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU2 GU 3 3 d2u1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU2 GU 3 d2u0 h1
theorem piece2 : (((LL.drop 44).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S2 d2g d2B d2U
abbrev S3 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 45).take 1
abbrev KB3 : List PEqualNP.Outside.L_meta_131354_aux.St := S3.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU3 : List PEqualNP.Outside.L_meta_131354_aux.St := S3.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3g : (S3.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b0 : ((KB3.take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b1 : (((KB3.drop 9).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b2 : (((KB3.drop 18).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b3 : (((KB3.drop 27).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b4 : (((KB3.drop 36).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b5 : (((KB3.drop 45).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b6 : (((KB3.drop 54)).all GB) = true := by decide +kernel
theorem d3B : (KB3.all GB) = true := by
  have h6 := d3b6
  have h5 : ((KB3.drop 45).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 45 9 d3b5 h6
  have h4 : ((KB3.drop 36).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 36 9 d3b4 h5
  have h3 : ((KB3.drop 27).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 27 9 d3b3 h4
  have h2 : ((KB3.drop 18).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 18 9 d3b2 h3
  have h1 : ((KB3.drop 9).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 9 9 d3b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB3 GB 9 d3b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3u0 : ((KU3.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3u1 : (((KU3.drop 3).take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3u2 : (((KU3.drop 6)).all GU) = true := by decide +kernel
theorem d3U : (KU3.all GU) = true := by
  have h2 := d3u2
  have h1 : ((KU3.drop 3).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU3 GU 3 3 d3u1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU3 GU 3 d3u0 h1
theorem piece3 : (((LL.drop 45).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S3 d3g d3B d3U
abbrev S4 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 46).take 1
abbrev KB4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4g : (S4.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b0 : ((KB4.take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b1 : (((KB4.drop 5).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b2 : (((KB4.drop 10).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b3 : (((KB4.drop 15).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b4 : (((KB4.drop 20).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b5 : (((KB4.drop 25).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b6 : (((KB4.drop 30).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b7 : (((KB4.drop 35).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b8 : (((KB4.drop 40).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b9 : (((KB4.drop 45).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b10 : (((KB4.drop 50).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b11 : (((KB4.drop 55).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b12 : (((KB4.drop 60)).all GB) = true := by decide +kernel
theorem d4B : (KB4.all GB) = true := by
  have h12 := d4b12
  have h11 : ((KB4.drop 55).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 55 5 d4b11 h12
  have h10 : ((KB4.drop 50).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 50 5 d4b10 h11
  have h9 : ((KB4.drop 45).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 45 5 d4b9 h10
  have h8 : ((KB4.drop 40).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 40 5 d4b8 h9
  have h7 : ((KB4.drop 35).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 35 5 d4b7 h8
  have h6 : ((KB4.drop 30).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 30 5 d4b6 h7
  have h5 : ((KB4.drop 25).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 25 5 d4b5 h6
  have h4 : ((KB4.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 20 5 d4b4 h5
  have h3 : ((KB4.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 15 5 d4b3 h4
  have h2 : ((KB4.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 10 5 d4b2 h3
  have h1 : ((KB4.drop 5).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 5 5 d4b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB4 GB 5 d4b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u0 : ((KU4.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u1 : (((KU4.drop 3).take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u2 : (((KU4.drop 6).take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u3 : (((KU4.drop 9)).all GU) = true := by decide +kernel
theorem d4U : (KU4.all GU) = true := by
  have h3 := d4u3
  have h2 : ((KU4.drop 6).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU4 GU 6 3 d4u2 h3
  have h1 : ((KU4.drop 3).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU4 GU 3 3 d4u1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU4 GU 3 d4u0 h1
theorem piece4 : (((LL.drop 46).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S4 d4g d4B d4U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 47).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 42).take 6).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true := by
  have h5 := piece5
  have h4 : (((LL.drop 46).take 2).all FF) = true := take_split LL FF 46 1 1 piece4 h5
  have h3 : (((LL.drop 45).take 3).all FF) = true := take_split LL FF 45 1 2 piece3 h4
  have h2 : (((LL.drop 44).take 4).all FF) = true := take_split LL FF 44 1 3 piece2 h3
  have h1 : (((LL.drop 43).take 5).all FF) = true := take_split LL FF 43 1 4 piece1 h2
  have h0 : (((LL.drop 42).take 6).all FF) = true := take_split LL FF 42 1 5 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BU_42

theorem PEqualNP.Outside.L_lib_22379_part_BU_42 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 42).take 6).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BU_42.whole

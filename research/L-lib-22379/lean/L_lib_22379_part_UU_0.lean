import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_UU_0

abbrev LL : List PEqualNP.Outside.L_meta_131354_aux.St := ((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10))
abbrev FF : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 10 s.ls s.pz s.ws)
abbrev GB : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9 10 s.ls s.pz s.ws)
abbrev GU : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9 9 s.ls s.pz s.ws)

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

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := LL.take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 5).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 10).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b3 : (((KB0.drop 15).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b4 : (((KB0.drop 20).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b5 : (((KB0.drop 25).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b6 : (((KB0.drop 30)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h6 := d0b6
  have h5 : ((KB0.drop 25).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 25 5 d0b5 h6
  have h4 : ((KB0.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 20 5 d0b4 h5
  have h3 : ((KB0.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 15 5 d0b3 h4
  have h2 : ((KB0.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 10 5 d0b2 h3
  have h1 : ((KB0.drop 5).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 5 5 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 5 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u1 : (((KU0.drop 1)).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := by
  have h1 := d0u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU0 GU 1 d0u0 h1
theorem piece0 : ((LL.take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S0 d0g d0B d0U
abbrev S1 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 1).take 1
abbrev KB1 : List PEqualNP.Outside.L_meta_131354_aux.St := S1.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU1 : List PEqualNP.Outside.L_meta_131354_aux.St := S1.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1g : (S1.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b0 : ((KB1.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b1 : (((KB1.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b2 : (((KB1.drop 26).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b3 : (((KB1.drop 39)).all GB) = true := by decide +kernel
theorem d1B : (KB1.all GB) = true := by
  have h3 := d1b3
  have h2 : ((KB1.drop 26).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 26 13 d1b2 h3
  have h1 : ((KB1.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 13 13 d1b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB1 GB 13 d1b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1u0 : ((KU1).all GU) = true := by decide +kernel
theorem d1U : (KU1.all GU) = true := d1u0
theorem piece1 : (((LL.drop 1).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S1 d1g d1B d1U
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 2).take 1
abbrev KB2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2g : (S2.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b0 : ((KB2.take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b1 : (((KB2.drop 5).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b2 : (((KB2.drop 10).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b3 : (((KB2.drop 15).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b4 : (((KB2.drop 20).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b5 : (((KB2.drop 25)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h5 := d2b5
  have h4 : ((KB2.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 20 5 d2b4 h5
  have h3 : ((KB2.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 15 5 d2b3 h4
  have h2 : ((KB2.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 10 5 d2b2 h3
  have h1 : ((KB2.drop 5).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 5 5 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 5 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u1 : (((KU2.drop 1)).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := by
  have h1 := d2u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU2 GU 1 d2u0 h1
theorem piece2 : (((LL.drop 2).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S2 d2g d2B d2U
abbrev S3 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 3).take 1
abbrev KB3 : List PEqualNP.Outside.L_meta_131354_aux.St := S3.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU3 : List PEqualNP.Outside.L_meta_131354_aux.St := S3.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3g : (S3.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b0 : ((KB3.take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b1 : (((KB3.drop 12).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b2 : (((KB3.drop 24).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b3 : (((KB3.drop 36)).all GB) = true := by decide +kernel
theorem d3B : (KB3.all GB) = true := by
  have h3 := d3b3
  have h2 : ((KB3.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 24 12 d3b2 h3
  have h1 : ((KB3.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 12 12 d3b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB3 GB 12 d3b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3u0 : ((KU3).all GU) = true := by decide +kernel
theorem d3U : (KU3.all GU) = true := d3u0
theorem piece3 : (((LL.drop 3).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S3 d3g d3B d3U
abbrev S4 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 4).take 1
abbrev KB4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4g : (S4.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b0 : ((KB4.take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b1 : (((KB4.drop 6).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b2 : (((KB4.drop 12).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b3 : (((KB4.drop 18).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b4 : (((KB4.drop 24)).all GB) = true := by decide +kernel
theorem d4B : (KB4.all GB) = true := by
  have h4 := d4b4
  have h3 : ((KB4.drop 18).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 18 6 d4b3 h4
  have h2 : ((KB4.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 12 6 d4b2 h3
  have h1 : ((KB4.drop 6).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 6 6 d4b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB4 GB 6 d4b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u0 : ((KU4.take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u1 : (((KU4.drop 2)).all GU) = true := by decide +kernel
theorem d4U : (KU4.all GU) = true := by
  have h1 := d4u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU4 GU 2 d4u0 h1
theorem piece4 : (((LL.drop 4).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S4 d4g d4B d4U
abbrev S5 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 5).take 1
abbrev KB5 : List PEqualNP.Outside.L_meta_131354_aux.St := S5.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU5 : List PEqualNP.Outside.L_meta_131354_aux.St := S5.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5g : (S5.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b0 : ((KB5.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b1 : (((KB5.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b2 : (((KB5.drop 28).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b3 : (((KB5.drop 42)).all GB) = true := by decide +kernel
theorem d5B : (KB5.all GB) = true := by
  have h3 := d5b3
  have h2 : ((KB5.drop 28).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB5 GB 28 14 d5b2 h3
  have h1 : ((KB5.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB5 GB 14 14 d5b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB5 GB 14 d5b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5u0 : ((KU5.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5u1 : (((KU5.drop 1)).all GU) = true := by decide +kernel
theorem d5U : (KU5.all GU) = true := by
  have h1 := d5u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU5 GU 1 d5u0 h1
theorem piece5 : (((LL.drop 5).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S5 d5g d5B d5U
abbrev S6 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 6).take 1
abbrev KB6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6g : (S6.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b0 : ((KB6.take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b1 : (((KB6.drop 10).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b2 : (((KB6.drop 20).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b3 : (((KB6.drop 30).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b4 : (((KB6.drop 40).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b5 : (((KB6.drop 50)).all GB) = true := by decide +kernel
theorem d6B : (KB6.all GB) = true := by
  have h5 := d6b5
  have h4 : ((KB6.drop 40).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 40 10 d6b4 h5
  have h3 : ((KB6.drop 30).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 30 10 d6b3 h4
  have h2 : ((KB6.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 20 10 d6b2 h3
  have h1 : ((KB6.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 10 10 d6b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB6 GB 10 d6b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u0 : ((KU6.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u1 : (((KU6.drop 1)).all GU) = true := by decide +kernel
theorem d6U : (KU6.all GU) = true := by
  have h1 := d6u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU6 GU 1 d6u0 h1
theorem piece6 : (((LL.drop 6).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S6 d6g d6B d6U
abbrev S7 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 7).take 1
abbrev KB7 : List PEqualNP.Outside.L_meta_131354_aux.St := S7.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU7 : List PEqualNP.Outside.L_meta_131354_aux.St := S7.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7g : (S7.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b0 : ((KB7.take 18).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b1 : (((KB7.drop 18).take 18).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b2 : (((KB7.drop 36)).all GB) = true := by decide +kernel
theorem d7B : (KB7.all GB) = true := by
  have h2 := d7b2
  have h1 : ((KB7.drop 18).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB7 GB 18 18 d7b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB7 GB 18 d7b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7u0 : ((KU7).all GU) = true := by decide +kernel
theorem d7U : (KU7.all GU) = true := d7u0
theorem piece7 : (((LL.drop 7).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S7 d7g d7B d7U
abbrev S8 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 8).take 1
abbrev KB8 : List PEqualNP.Outside.L_meta_131354_aux.St := S8.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU8 : List PEqualNP.Outside.L_meta_131354_aux.St := S8.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8g : (S8.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b0 : ((KB8.take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b1 : (((KB8.drop 5).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b2 : (((KB8.drop 10).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b3 : (((KB8.drop 15).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b4 : (((KB8.drop 20)).all GB) = true := by decide +kernel
theorem d8B : (KB8.all GB) = true := by
  have h4 := d8b4
  have h3 : ((KB8.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB8 GB 15 5 d8b3 h4
  have h2 : ((KB8.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB8 GB 10 5 d8b2 h3
  have h1 : ((KB8.drop 5).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB8 GB 5 5 d8b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB8 GB 5 d8b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8u0 : ((KU8.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8u1 : (((KU8.drop 1)).all GU) = true := by decide +kernel
theorem d8U : (KU8.all GU) = true := by
  have h1 := d8u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU8 GU 1 d8u0 h1
theorem piece8 : (((LL.drop 8).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 9 S8 d8g d8B d8U

theorem whole : ((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).take 9).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 10 s.ls s.pz s.ws)) = true := by
  have h8 := piece8
  have h7 : (((LL.drop 7).take 2).all FF) = true := take_split LL FF 7 1 1 piece7 h8
  have h6 : (((LL.drop 6).take 3).all FF) = true := take_split LL FF 6 1 2 piece6 h7
  have h5 : (((LL.drop 5).take 4).all FF) = true := take_split LL FF 5 1 3 piece5 h6
  have h4 : (((LL.drop 4).take 5).all FF) = true := take_split LL FF 4 1 4 piece4 h5
  have h3 : (((LL.drop 3).take 6).all FF) = true := take_split LL FF 3 1 5 piece3 h4
  have h2 : (((LL.drop 2).take 7).all FF) = true := take_split LL FF 2 1 6 piece2 h3
  have h1 : (((LL.drop 1).take 8).all FF) = true := take_split LL FF 1 1 7 piece1 h2
  have h0 : ((LL.take 9).all FF) = true := take_split0 LL FF 1 8 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_UU_0

theorem PEqualNP.Outside.L_lib_22379_part_UU_0 : ((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).take 9).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 10 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_UU_0.whole

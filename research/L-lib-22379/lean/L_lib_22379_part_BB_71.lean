import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BB_71

abbrev LL : List PEqualNP.Outside.L_meta_131354_aux.St := ((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10))
abbrev FF : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)
abbrev GB : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9 12 s.ls s.pz s.ws)
abbrev GU : PEqualNP.Outside.L_meta_131354_aux.St → Bool := (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9 11 s.ls s.pz s.ws)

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

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 71).take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 16).take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 32)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h2 := d0b2
  have h1 : ((KB0.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 16 16 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 16 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := d0u0
theorem piece0 : (((LL.drop 71).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S0 d0g d0B d0U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 72).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece2 : (((LL.drop 74).take 3).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 77).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece4 : (((LL.drop 79).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 80).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece6 : (((LL.drop 81).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 82).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 84).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 86).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 88).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 90).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece12 : (((LL.drop 92).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece13 : (((LL.drop 94).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 95).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 96).take 1).all FF) = true := by decide +kernel
abbrev S16 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 97).take 1
abbrev KB16 : List PEqualNP.Outside.L_meta_131354_aux.St := S16.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU16 : List PEqualNP.Outside.L_meta_131354_aux.St := S16.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16g : (S16.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16b0 : ((KB16.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16b1 : (((KB16.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16b2 : (((KB16.drop 26).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16b3 : (((KB16.drop 39)).all GB) = true := by decide +kernel
theorem d16B : (KB16.all GB) = true := by
  have h3 := d16b3
  have h2 : ((KB16.drop 26).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB16 GB 26 13 d16b2 h3
  have h1 : ((KB16.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB16 GB 13 13 d16b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB16 GB 13 d16b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16u0 : ((KU16.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16u1 : (((KU16.drop 1)).all GU) = true := by decide +kernel
theorem d16U : (KU16.all GU) = true := by
  have h1 := d16u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU16 GU 1 d16u0 h1
theorem piece16 : (((LL.drop 97).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S16 d16g d16B d16U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece17 : (((LL.drop 98).take 1).all FF) = true := by decide +kernel
abbrev S18 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 99).take 1
abbrev KB18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18g : (S18.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b0 : ((KB18.take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b1 : (((KB18.drop 15).take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b2 : (((KB18.drop 30)).all GB) = true := by decide +kernel
theorem d18B : (KB18.all GB) = true := by
  have h2 := d18b2
  have h1 : ((KB18.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB18 GB 15 15 d18b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB18 GB 15 d18b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18u0 : ((KU18).all GU) = true := by decide +kernel
theorem d18U : (KU18.all GU) = true := d18u0
theorem piece18 : (((LL.drop 99).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S18 d18g d18B d18U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece19 : (((LL.drop 100).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece20 : (((LL.drop 101).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece21 : (((LL.drop 102).take 1).all FF) = true := by decide +kernel
abbrev S22 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 103).take 1
abbrev KB22 : List PEqualNP.Outside.L_meta_131354_aux.St := S22.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU22 : List PEqualNP.Outside.L_meta_131354_aux.St := S22.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22g : (S22.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22b0 : ((KB22.take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22b1 : (((KB22.drop 12).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22b2 : (((KB22.drop 24)).all GB) = true := by decide +kernel
theorem d22B : (KB22.all GB) = true := by
  have h2 := d22b2
  have h1 : ((KB22.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB22 GB 12 12 d22b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB22 GB 12 d22b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22u0 : ((KU22).all GU) = true := by decide +kernel
theorem d22U : (KU22.all GU) = true := d22u0
theorem piece22 : (((LL.drop 103).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S22 d22g d22B d22U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece23 : (((LL.drop 104).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece24 : (((LL.drop 105).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece25 : (((LL.drop 106).take 1).all FF) = true := by decide +kernel
abbrev S26 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 107).take 1
abbrev KB26 : List PEqualNP.Outside.L_meta_131354_aux.St := S26.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU26 : List PEqualNP.Outside.L_meta_131354_aux.St := S26.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26g : (S26.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26b0 : ((KB26.take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26b1 : (((KB26.drop 12).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26b2 : (((KB26.drop 24)).all GB) = true := by decide +kernel
theorem d26B : (KB26.all GB) = true := by
  have h2 := d26b2
  have h1 : ((KB26.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB26 GB 12 12 d26b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB26 GB 12 d26b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26u0 : ((KU26).all GU) = true := by decide +kernel
theorem d26U : (KU26.all GU) = true := d26u0
theorem piece26 : (((LL.drop 107).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S26 d26g d26B d26U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece27 : (((LL.drop 108).take 1).all FF) = true := by decide +kernel
abbrev S28 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 109).take 1
abbrev KB28 : List PEqualNP.Outside.L_meta_131354_aux.St := S28.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU28 : List PEqualNP.Outside.L_meta_131354_aux.St := S28.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28g : (S28.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28b0 : ((KB28.take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28b1 : (((KB28.drop 16).take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28b2 : (((KB28.drop 32)).all GB) = true := by decide +kernel
theorem d28B : (KB28.all GB) = true := by
  have h2 := d28b2
  have h1 : ((KB28.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB28 GB 16 16 d28b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB28 GB 16 d28b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d28u0 : ((KU28).all GU) = true := by decide +kernel
theorem d28U : (KU28.all GU) = true := d28u0
theorem piece28 : (((LL.drop 109).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S28 d28g d28B d28U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece29 : (((LL.drop 110).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece30 : (((LL.drop 111).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece31 : (((LL.drop 112).take 3).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece32 : (((LL.drop 115).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece33 : (((LL.drop 117).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece34 : (((LL.drop 119).take 2).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 71).take 50).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true := by
  have h34 := piece34
  have h33 : (((LL.drop 117).take 4).all FF) = true := take_split LL FF 117 2 2 piece33 h34
  have h32 : (((LL.drop 115).take 6).all FF) = true := take_split LL FF 115 2 4 piece32 h33
  have h31 : (((LL.drop 112).take 9).all FF) = true := take_split LL FF 112 3 6 piece31 h32
  have h30 : (((LL.drop 111).take 10).all FF) = true := take_split LL FF 111 1 9 piece30 h31
  have h29 : (((LL.drop 110).take 11).all FF) = true := take_split LL FF 110 1 10 piece29 h30
  have h28 : (((LL.drop 109).take 12).all FF) = true := take_split LL FF 109 1 11 piece28 h29
  have h27 : (((LL.drop 108).take 13).all FF) = true := take_split LL FF 108 1 12 piece27 h28
  have h26 : (((LL.drop 107).take 14).all FF) = true := take_split LL FF 107 1 13 piece26 h27
  have h25 : (((LL.drop 106).take 15).all FF) = true := take_split LL FF 106 1 14 piece25 h26
  have h24 : (((LL.drop 105).take 16).all FF) = true := take_split LL FF 105 1 15 piece24 h25
  have h23 : (((LL.drop 104).take 17).all FF) = true := take_split LL FF 104 1 16 piece23 h24
  have h22 : (((LL.drop 103).take 18).all FF) = true := take_split LL FF 103 1 17 piece22 h23
  have h21 : (((LL.drop 102).take 19).all FF) = true := take_split LL FF 102 1 18 piece21 h22
  have h20 : (((LL.drop 101).take 20).all FF) = true := take_split LL FF 101 1 19 piece20 h21
  have h19 : (((LL.drop 100).take 21).all FF) = true := take_split LL FF 100 1 20 piece19 h20
  have h18 : (((LL.drop 99).take 22).all FF) = true := take_split LL FF 99 1 21 piece18 h19
  have h17 : (((LL.drop 98).take 23).all FF) = true := take_split LL FF 98 1 22 piece17 h18
  have h16 : (((LL.drop 97).take 24).all FF) = true := take_split LL FF 97 1 23 piece16 h17
  have h15 : (((LL.drop 96).take 25).all FF) = true := take_split LL FF 96 1 24 piece15 h16
  have h14 : (((LL.drop 95).take 26).all FF) = true := take_split LL FF 95 1 25 piece14 h15
  have h13 : (((LL.drop 94).take 27).all FF) = true := take_split LL FF 94 1 26 piece13 h14
  have h12 : (((LL.drop 92).take 29).all FF) = true := take_split LL FF 92 2 27 piece12 h13
  have h11 : (((LL.drop 90).take 31).all FF) = true := take_split LL FF 90 2 29 piece11 h12
  have h10 : (((LL.drop 88).take 33).all FF) = true := take_split LL FF 88 2 31 piece10 h11
  have h9 : (((LL.drop 86).take 35).all FF) = true := take_split LL FF 86 2 33 piece9 h10
  have h8 : (((LL.drop 84).take 37).all FF) = true := take_split LL FF 84 2 35 piece8 h9
  have h7 : (((LL.drop 82).take 39).all FF) = true := take_split LL FF 82 2 37 piece7 h8
  have h6 : (((LL.drop 81).take 40).all FF) = true := take_split LL FF 81 1 39 piece6 h7
  have h5 : (((LL.drop 80).take 41).all FF) = true := take_split LL FF 80 1 40 piece5 h6
  have h4 : (((LL.drop 79).take 42).all FF) = true := take_split LL FF 79 1 41 piece4 h5
  have h3 : (((LL.drop 77).take 44).all FF) = true := take_split LL FF 77 2 42 piece3 h4
  have h2 : (((LL.drop 74).take 47).all FF) = true := take_split LL FF 74 3 44 piece2 h3
  have h1 : (((LL.drop 72).take 49).all FF) = true := take_split LL FF 72 2 47 piece1 h2
  have h0 : (((LL.drop 71).take 50).all FF) = true := take_split LL FF 71 1 49 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BB_71

theorem PEqualNP.Outside.L_lib_22379_part_BB_71 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 71).take 50).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BB_71.whole

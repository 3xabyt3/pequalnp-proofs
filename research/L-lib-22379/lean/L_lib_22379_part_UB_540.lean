import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_UB_540

abbrev LL : List PEqualNP.Outside.L_meta_131354_aux.St := ((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10))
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece0 : (((LL.drop 540).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 541).take 1).all FF) = true := by decide +kernel
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 542).take 1
abbrev KB2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2g : (S2.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b0 : ((KB2.take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b1 : (((KB2.drop 9).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b2 : (((KB2.drop 18).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b3 : (((KB2.drop 27)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h3 := d2b3
  have h2 : ((KB2.drop 18).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 18 9 d2b2 h3
  have h1 : ((KB2.drop 9).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 9 9 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 9 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2.take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u1 : (((KU2.drop 2)).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := by
  have h1 := d2u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU2 GU 2 d2u0 h1
theorem piece2 : (((LL.drop 542).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S2 d2g d2B d2U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 543).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece4 : (((LL.drop 544).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 545).take 1).all FF) = true := by decide +kernel
abbrev S6 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 546).take 1
abbrev KB6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6g : (S6.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b0 : ((KB6.take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b1 : (((KB6.drop 12).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b2 : (((KB6.drop 24).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b3 : (((KB6.drop 36)).all GB) = true := by decide +kernel
theorem d6B : (KB6.all GB) = true := by
  have h3 := d6b3
  have h2 : ((KB6.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 24 12 d6b2 h3
  have h1 : ((KB6.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 12 12 d6b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB6 GB 12 d6b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u0 : ((KU6).all GU) = true := by decide +kernel
theorem d6U : (KU6.all GU) = true := d6u0
theorem piece6 : (((LL.drop 546).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S6 d6g d6B d6U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 547).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 548).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 549).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 550).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 551).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece12 : (((LL.drop 552).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece13 : (((LL.drop 553).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 554).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 555).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece16 : (((LL.drop 556).take 1).all FF) = true := by decide +kernel
abbrev S17 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 557).take 1
abbrev KB17 : List PEqualNP.Outside.L_meta_131354_aux.St := S17.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU17 : List PEqualNP.Outside.L_meta_131354_aux.St := S17.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17g : (S17.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b0 : ((KB17.take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b1 : (((KB17.drop 11).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b2 : (((KB17.drop 22)).all GB) = true := by decide +kernel
theorem d17B : (KB17.all GB) = true := by
  have h2 := d17b2
  have h1 : ((KB17.drop 11).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB17 GB 11 11 d17b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB17 GB 11 d17b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17u0 : ((KU17).all GU) = true := by decide +kernel
theorem d17U : (KU17.all GU) = true := d17u0
theorem piece17 : (((LL.drop 557).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S17 d17g d17B d17U
abbrev S18 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 558).take 1
abbrev KB18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18g : (S18.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b0 : ((KB18.take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b1 : (((KB18.drop 11).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b2 : (((KB18.drop 22)).all GB) = true := by decide +kernel
theorem d18B : (KB18.all GB) = true := by
  have h2 := d18b2
  have h1 : ((KB18.drop 11).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB18 GB 11 11 d18b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB18 GB 11 d18b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18u0 : ((KU18).all GU) = true := by decide +kernel
theorem d18U : (KU18.all GU) = true := d18u0
theorem piece18 : (((LL.drop 558).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S18 d18g d18B d18U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece19 : (((LL.drop 559).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece20 : (((LL.drop 560).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece21 : (((LL.drop 561).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece22 : (((LL.drop 562).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece23 : (((LL.drop 563).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece24 : (((LL.drop 564).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece25 : (((LL.drop 565).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece26 : (((LL.drop 566).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece27 : (((LL.drop 567)).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 540)).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true := by
  have h27 := piece27
  have h26 : ((LL.drop 566).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 566 1 piece26 h27
  have h25 : ((LL.drop 565).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 565 1 piece25 h26
  have h24 : ((LL.drop 564).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 564 1 piece24 h25
  have h23 : ((LL.drop 563).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 563 1 piece23 h24
  have h22 : ((LL.drop 562).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 562 1 piece22 h23
  have h21 : ((LL.drop 561).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 561 1 piece21 h22
  have h20 : ((LL.drop 560).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 560 1 piece20 h21
  have h19 : ((LL.drop 559).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 559 1 piece19 h20
  have h18 : ((LL.drop 558).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 558 1 piece18 h19
  have h17 : ((LL.drop 557).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 557 1 piece17 h18
  have h16 : ((LL.drop 556).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 556 1 piece16 h17
  have h15 : ((LL.drop 555).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 555 1 piece15 h16
  have h14 : ((LL.drop 554).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 554 1 piece14 h15
  have h13 : ((LL.drop 553).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 553 1 piece13 h14
  have h12 : ((LL.drop 552).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 552 1 piece12 h13
  have h11 : ((LL.drop 551).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 551 1 piece11 h12
  have h10 : ((LL.drop 550).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 550 1 piece10 h11
  have h9 : ((LL.drop 549).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 549 1 piece9 h10
  have h8 : ((LL.drop 548).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 548 1 piece8 h9
  have h7 : ((LL.drop 547).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 547 1 piece7 h8
  have h6 : ((LL.drop 546).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 546 1 piece6 h7
  have h5 : ((LL.drop 545).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 545 1 piece5 h6
  have h4 : ((LL.drop 544).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 544 1 piece4 h5
  have h3 : ((LL.drop 543).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 543 1 piece3 h4
  have h2 : ((LL.drop 542).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 542 1 piece2 h3
  have h1 : ((LL.drop 541).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 541 1 piece1 h2
  have h0 : ((LL.drop 540).all FF) = true := PEqualNP.Outside.L_meta_131354_aux.all_next LL FF 540 1 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_UB_540

theorem PEqualNP.Outside.L_lib_22379_part_UB_540 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 540)).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_UB_540.whole

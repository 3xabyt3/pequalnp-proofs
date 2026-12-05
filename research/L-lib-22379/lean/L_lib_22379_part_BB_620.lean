import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BB_620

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece0 : (((LL.drop 620).take 2).all FF) = true := by decide +kernel
abbrev S1 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 622).take 1
abbrev KB1 : List PEqualNP.Outside.L_meta_131354_aux.St := S1.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU1 : List PEqualNP.Outside.L_meta_131354_aux.St := S1.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1g : (S1.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b0 : ((KB1.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b1 : (((KB1.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1b2 : (((KB1.drop 28)).all GB) = true := by decide +kernel
theorem d1B : (KB1.all GB) = true := by
  have h2 := d1b2
  have h1 : ((KB1.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB1 GB 14 14 d1b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB1 GB 14 d1b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d1u0 : ((KU1).all GU) = true := by decide +kernel
theorem d1U : (KU1.all GU) = true := d1u0
theorem piece1 : (((LL.drop 622).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S1 d1g d1B d1U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece2 : (((LL.drop 623).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 624).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece4 : (((LL.drop 626).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 627).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece6 : (((LL.drop 628).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 629).take 1).all FF) = true := by decide +kernel
abbrev S8 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 630).take 1
abbrev KB8 : List PEqualNP.Outside.L_meta_131354_aux.St := S8.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU8 : List PEqualNP.Outside.L_meta_131354_aux.St := S8.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8g : (S8.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b0 : ((KB8.take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b1 : (((KB8.drop 10).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b2 : (((KB8.drop 20).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b3 : (((KB8.drop 30)).all GB) = true := by decide +kernel
theorem d8B : (KB8.all GB) = true := by
  have h3 := d8b3
  have h2 : ((KB8.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB8 GB 20 10 d8b2 h3
  have h1 : ((KB8.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB8 GB 10 10 d8b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB8 GB 10 d8b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8u0 : ((KU8.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8u1 : (((KU8.drop 1)).all GU) = true := by decide +kernel
theorem d8U : (KU8.all GU) = true := by
  have h1 := d8u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU8 GU 1 d8u0 h1
theorem piece8 : (((LL.drop 630).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S8 d8g d8B d8U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 631).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 633).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 635).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece12 : (((LL.drop 636).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece13 : (((LL.drop 637).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 639).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 641).take 2).all FF) = true := by decide +kernel
abbrev S16 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 643).take 1
abbrev KB16 : List PEqualNP.Outside.L_meta_131354_aux.St := S16.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU16 : List PEqualNP.Outside.L_meta_131354_aux.St := S16.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16g : (S16.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16b0 : ((KB16.take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16b1 : (((KB16.drop 16).take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16b2 : (((KB16.drop 32)).all GB) = true := by decide +kernel
theorem d16B : (KB16.all GB) = true := by
  have h2 := d16b2
  have h1 : ((KB16.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB16 GB 16 16 d16b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB16 GB 16 d16b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d16u0 : ((KU16).all GU) = true := by decide +kernel
theorem d16U : (KU16.all GU) = true := d16u0
theorem piece16 : (((LL.drop 643).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S16 d16g d16B d16U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece17 : (((LL.drop 644).take 1).all FF) = true := by decide +kernel
abbrev S18 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 645).take 1
abbrev KB18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18g : (S18.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b0 : ((KB18.take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b1 : (((KB18.drop 16).take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b2 : (((KB18.drop 32)).all GB) = true := by decide +kernel
theorem d18B : (KB18.all GB) = true := by
  have h2 := d18b2
  have h1 : ((KB18.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB18 GB 16 16 d18b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB18 GB 16 d18b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18u0 : ((KU18).all GU) = true := by decide +kernel
theorem d18U : (KU18.all GU) = true := d18u0
theorem piece18 : (((LL.drop 645).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S18 d18g d18B d18U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece19 : (((LL.drop 646).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece20 : (((LL.drop 647).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece21 : (((LL.drop 648).take 1).all FF) = true := by decide +kernel
abbrev S22 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 649).take 1
abbrev KB22 : List PEqualNP.Outside.L_meta_131354_aux.St := S22.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU22 : List PEqualNP.Outside.L_meta_131354_aux.St := S22.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22g : (S22.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22b0 : ((KB22.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22b1 : (((KB22.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22b2 : (((KB22.drop 26)).all GB) = true := by decide +kernel
theorem d22B : (KB22.all GB) = true := by
  have h2 := d22b2
  have h1 : ((KB22.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB22 GB 13 13 d22b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB22 GB 13 d22b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d22u0 : ((KU22).all GU) = true := by decide +kernel
theorem d22U : (KU22.all GU) = true := d22u0
theorem piece22 : (((LL.drop 649).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S22 d22g d22B d22U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece23 : (((LL.drop 650).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece24 : (((LL.drop 651).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece25 : (((LL.drop 652).take 1).all FF) = true := by decide +kernel
abbrev S26 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 653).take 1
abbrev KB26 : List PEqualNP.Outside.L_meta_131354_aux.St := S26.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU26 : List PEqualNP.Outside.L_meta_131354_aux.St := S26.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26g : (S26.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26b0 : ((KB26.take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26b1 : (((KB26.drop 6).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26b2 : (((KB26.drop 12).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26b3 : (((KB26.drop 18)).all GB) = true := by decide +kernel
theorem d26B : (KB26.all GB) = true := by
  have h3 := d26b3
  have h2 : ((KB26.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB26 GB 12 6 d26b2 h3
  have h1 : ((KB26.drop 6).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB26 GB 6 6 d26b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB26 GB 6 d26b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26u0 : ((KU26.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d26u1 : (((KU26.drop 1)).all GU) = true := by decide +kernel
theorem d26U : (KU26.all GU) = true := by
  have h1 := d26u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU26 GU 1 d26u0 h1
theorem piece26 : (((LL.drop 653).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S26 d26g d26B d26U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece27 : (((LL.drop 654).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 620).take 35).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true := by
  have h27 := piece27
  have h26 : (((LL.drop 653).take 2).all FF) = true := take_split LL FF 653 1 1 piece26 h27
  have h25 : (((LL.drop 652).take 3).all FF) = true := take_split LL FF 652 1 2 piece25 h26
  have h24 : (((LL.drop 651).take 4).all FF) = true := take_split LL FF 651 1 3 piece24 h25
  have h23 : (((LL.drop 650).take 5).all FF) = true := take_split LL FF 650 1 4 piece23 h24
  have h22 : (((LL.drop 649).take 6).all FF) = true := take_split LL FF 649 1 5 piece22 h23
  have h21 : (((LL.drop 648).take 7).all FF) = true := take_split LL FF 648 1 6 piece21 h22
  have h20 : (((LL.drop 647).take 8).all FF) = true := take_split LL FF 647 1 7 piece20 h21
  have h19 : (((LL.drop 646).take 9).all FF) = true := take_split LL FF 646 1 8 piece19 h20
  have h18 : (((LL.drop 645).take 10).all FF) = true := take_split LL FF 645 1 9 piece18 h19
  have h17 : (((LL.drop 644).take 11).all FF) = true := take_split LL FF 644 1 10 piece17 h18
  have h16 : (((LL.drop 643).take 12).all FF) = true := take_split LL FF 643 1 11 piece16 h17
  have h15 : (((LL.drop 641).take 14).all FF) = true := take_split LL FF 641 2 12 piece15 h16
  have h14 : (((LL.drop 639).take 16).all FF) = true := take_split LL FF 639 2 14 piece14 h15
  have h13 : (((LL.drop 637).take 18).all FF) = true := take_split LL FF 637 2 16 piece13 h14
  have h12 : (((LL.drop 636).take 19).all FF) = true := take_split LL FF 636 1 18 piece12 h13
  have h11 : (((LL.drop 635).take 20).all FF) = true := take_split LL FF 635 1 19 piece11 h12
  have h10 : (((LL.drop 633).take 22).all FF) = true := take_split LL FF 633 2 20 piece10 h11
  have h9 : (((LL.drop 631).take 24).all FF) = true := take_split LL FF 631 2 22 piece9 h10
  have h8 : (((LL.drop 630).take 25).all FF) = true := take_split LL FF 630 1 24 piece8 h9
  have h7 : (((LL.drop 629).take 26).all FF) = true := take_split LL FF 629 1 25 piece7 h8
  have h6 : (((LL.drop 628).take 27).all FF) = true := take_split LL FF 628 1 26 piece6 h7
  have h5 : (((LL.drop 627).take 28).all FF) = true := take_split LL FF 627 1 27 piece5 h6
  have h4 : (((LL.drop 626).take 29).all FF) = true := take_split LL FF 626 1 28 piece4 h5
  have h3 : (((LL.drop 624).take 31).all FF) = true := take_split LL FF 624 2 29 piece3 h4
  have h2 : (((LL.drop 623).take 32).all FF) = true := take_split LL FF 623 1 31 piece2 h3
  have h1 : (((LL.drop 622).take 33).all FF) = true := take_split LL FF 622 1 32 piece1 h2
  have h0 : (((LL.drop 620).take 35).all FF) = true := take_split LL FF 620 2 33 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BB_620

theorem PEqualNP.Outside.L_lib_22379_part_BB_620 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 620).take 35).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BB_620.whole

import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_UB_336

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

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 336).take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 15).take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 30)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h2 := d0b2
  have h1 : ((KB0.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 15 15 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 15 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := d0u0
theorem piece0 : (((LL.drop 336).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S0 d0g d0B d0U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 337).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece2 : (((LL.drop 338).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 339).take 1).all FF) = true := by decide +kernel
abbrev S4 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 340).take 1
abbrev KB4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4g : (S4.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b0 : ((KB4.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b1 : (((KB4.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b2 : (((KB4.drop 28)).all GB) = true := by decide +kernel
theorem d4B : (KB4.all GB) = true := by
  have h2 := d4b2
  have h1 : ((KB4.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 14 14 d4b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB4 GB 14 d4b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u0 : ((KU4).all GU) = true := by decide +kernel
theorem d4U : (KU4.all GU) = true := d4u0
theorem piece4 : (((LL.drop 340).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S4 d4g d4B d4U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 341).take 1).all FF) = true := by decide +kernel
abbrev S6 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 342).take 1
abbrev KB6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6g : (S6.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b0 : ((KB6.take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b1 : (((KB6.drop 8).take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b2 : (((KB6.drop 16).take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b3 : (((KB6.drop 24).take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b4 : (((KB6.drop 32)).all GB) = true := by decide +kernel
theorem d6B : (KB6.all GB) = true := by
  have h4 := d6b4
  have h3 : ((KB6.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 24 8 d6b3 h4
  have h2 : ((KB6.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 16 8 d6b2 h3
  have h1 : ((KB6.drop 8).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 8 8 d6b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB6 GB 8 d6b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u0 : ((KU6.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u1 : (((KU6.drop 1)).all GU) = true := by decide +kernel
theorem d6U : (KU6.all GU) = true := by
  have h1 := d6u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU6 GU 1 d6u0 h1
theorem piece6 : (((LL.drop 342).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S6 d6g d6B d6U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 343).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 344).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 345).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 346).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 347).take 1).all FF) = true := by decide +kernel
abbrev S12 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 348).take 1
abbrev KB12 : List PEqualNP.Outside.L_meta_131354_aux.St := S12.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU12 : List PEqualNP.Outside.L_meta_131354_aux.St := S12.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12g : (S12.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12b0 : ((KB12.take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12b1 : (((KB12.drop 11).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12b2 : (((KB12.drop 22)).all GB) = true := by decide +kernel
theorem d12B : (KB12.all GB) = true := by
  have h2 := d12b2
  have h1 : ((KB12.drop 11).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB12 GB 11 11 d12b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB12 GB 11 d12b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12u0 : ((KU12).all GU) = true := by decide +kernel
theorem d12U : (KU12.all GU) = true := d12u0
theorem piece12 : (((LL.drop 348).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S12 d12g d12B d12U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece13 : (((LL.drop 349).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 350).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 351).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece16 : (((LL.drop 352).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece17 : (((LL.drop 353).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece18 : (((LL.drop 354).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece19 : (((LL.drop 355).take 1).all FF) = true := by decide +kernel
abbrev S20 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 356).take 1
abbrev KB20 : List PEqualNP.Outside.L_meta_131354_aux.St := S20.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU20 : List PEqualNP.Outside.L_meta_131354_aux.St := S20.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20g : (S20.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b0 : ((KB20.take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b1 : (((KB20.drop 16).take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b2 : (((KB20.drop 32)).all GB) = true := by decide +kernel
theorem d20B : (KB20.all GB) = true := by
  have h2 := d20b2
  have h1 : ((KB20.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB20 GB 16 16 d20b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB20 GB 16 d20b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20u0 : ((KU20).all GU) = true := by decide +kernel
theorem d20U : (KU20.all GU) = true := d20u0
theorem piece20 : (((LL.drop 356).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S20 d20g d20B d20U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece21 : (((LL.drop 357).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece22 : (((LL.drop 358).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece23 : (((LL.drop 359).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece24 : (((LL.drop 360).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece25 : (((LL.drop 361).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece26 : (((LL.drop 362).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece27 : (((LL.drop 363).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece28 : (((LL.drop 364).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece29 : (((LL.drop 365).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece30 : (((LL.drop 366).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece31 : (((LL.drop 367).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece32 : (((LL.drop 368).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece33 : (((LL.drop 369).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece34 : (((LL.drop 370).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 336).take 35).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true := by
  have h34 := piece34
  have h33 : (((LL.drop 369).take 2).all FF) = true := take_split LL FF 369 1 1 piece33 h34
  have h32 : (((LL.drop 368).take 3).all FF) = true := take_split LL FF 368 1 2 piece32 h33
  have h31 : (((LL.drop 367).take 4).all FF) = true := take_split LL FF 367 1 3 piece31 h32
  have h30 : (((LL.drop 366).take 5).all FF) = true := take_split LL FF 366 1 4 piece30 h31
  have h29 : (((LL.drop 365).take 6).all FF) = true := take_split LL FF 365 1 5 piece29 h30
  have h28 : (((LL.drop 364).take 7).all FF) = true := take_split LL FF 364 1 6 piece28 h29
  have h27 : (((LL.drop 363).take 8).all FF) = true := take_split LL FF 363 1 7 piece27 h28
  have h26 : (((LL.drop 362).take 9).all FF) = true := take_split LL FF 362 1 8 piece26 h27
  have h25 : (((LL.drop 361).take 10).all FF) = true := take_split LL FF 361 1 9 piece25 h26
  have h24 : (((LL.drop 360).take 11).all FF) = true := take_split LL FF 360 1 10 piece24 h25
  have h23 : (((LL.drop 359).take 12).all FF) = true := take_split LL FF 359 1 11 piece23 h24
  have h22 : (((LL.drop 358).take 13).all FF) = true := take_split LL FF 358 1 12 piece22 h23
  have h21 : (((LL.drop 357).take 14).all FF) = true := take_split LL FF 357 1 13 piece21 h22
  have h20 : (((LL.drop 356).take 15).all FF) = true := take_split LL FF 356 1 14 piece20 h21
  have h19 : (((LL.drop 355).take 16).all FF) = true := take_split LL FF 355 1 15 piece19 h20
  have h18 : (((LL.drop 354).take 17).all FF) = true := take_split LL FF 354 1 16 piece18 h19
  have h17 : (((LL.drop 353).take 18).all FF) = true := take_split LL FF 353 1 17 piece17 h18
  have h16 : (((LL.drop 352).take 19).all FF) = true := take_split LL FF 352 1 18 piece16 h17
  have h15 : (((LL.drop 351).take 20).all FF) = true := take_split LL FF 351 1 19 piece15 h16
  have h14 : (((LL.drop 350).take 21).all FF) = true := take_split LL FF 350 1 20 piece14 h15
  have h13 : (((LL.drop 349).take 22).all FF) = true := take_split LL FF 349 1 21 piece13 h14
  have h12 : (((LL.drop 348).take 23).all FF) = true := take_split LL FF 348 1 22 piece12 h13
  have h11 : (((LL.drop 347).take 24).all FF) = true := take_split LL FF 347 1 23 piece11 h12
  have h10 : (((LL.drop 346).take 25).all FF) = true := take_split LL FF 346 1 24 piece10 h11
  have h9 : (((LL.drop 345).take 26).all FF) = true := take_split LL FF 345 1 25 piece9 h10
  have h8 : (((LL.drop 344).take 27).all FF) = true := take_split LL FF 344 1 26 piece8 h9
  have h7 : (((LL.drop 343).take 28).all FF) = true := take_split LL FF 343 1 27 piece7 h8
  have h6 : (((LL.drop 342).take 29).all FF) = true := take_split LL FF 342 1 28 piece6 h7
  have h5 : (((LL.drop 341).take 30).all FF) = true := take_split LL FF 341 1 29 piece5 h6
  have h4 : (((LL.drop 340).take 31).all FF) = true := take_split LL FF 340 1 30 piece4 h5
  have h3 : (((LL.drop 339).take 32).all FF) = true := take_split LL FF 339 1 31 piece3 h4
  have h2 : (((LL.drop 338).take 33).all FF) = true := take_split LL FF 338 1 32 piece2 h3
  have h1 : (((LL.drop 337).take 34).all FF) = true := take_split LL FF 337 1 33 piece1 h2
  have h0 : (((LL.drop 336).take 35).all FF) = true := take_split LL FF 336 1 34 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_UB_336

theorem PEqualNP.Outside.L_lib_22379_part_UB_336 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 336).take 35).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_UB_336.whole

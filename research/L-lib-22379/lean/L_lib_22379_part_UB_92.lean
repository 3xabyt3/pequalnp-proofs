import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_UB_92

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
theorem piece0 : (((LL.drop 92).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 93).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece2 : (((LL.drop 94).take 1).all FF) = true := by decide +kernel
abbrev S3 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 95).take 1
abbrev KB3 : List PEqualNP.Outside.L_meta_131354_aux.St := S3.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU3 : List PEqualNP.Outside.L_meta_131354_aux.St := S3.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3g : (S3.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b0 : ((KB3.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b1 : (((KB3.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3b2 : (((KB3.drop 28)).all GB) = true := by decide +kernel
theorem d3B : (KB3.all GB) = true := by
  have h2 := d3b2
  have h1 : ((KB3.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB3 GB 14 14 d3b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB3 GB 14 d3b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d3u0 : ((KU3).all GU) = true := by decide +kernel
theorem d3U : (KU3.all GU) = true := d3u0
theorem piece3 : (((LL.drop 95).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S3 d3g d3B d3U
abbrev S4 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 96).take 1
abbrev KB4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4g : (S4.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b0 : ((KB4.take 17).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b1 : (((KB4.drop 17).take 17).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b2 : (((KB4.drop 34)).all GB) = true := by decide +kernel
theorem d4B : (KB4.all GB) = true := by
  have h2 := d4b2
  have h1 : ((KB4.drop 17).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 17 17 d4b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB4 GB 17 d4b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u0 : ((KU4).all GU) = true := by decide +kernel
theorem d4U : (KU4.all GU) = true := d4u0
theorem piece4 : (((LL.drop 96).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S4 d4g d4B d4U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 97).take 1).all FF) = true := by decide +kernel
abbrev S6 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 98).take 1
abbrev KB6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU6 : List PEqualNP.Outside.L_meta_131354_aux.St := S6.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6g : (S6.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b0 : ((KB6.take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b1 : (((KB6.drop 6).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b2 : (((KB6.drop 12).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b3 : (((KB6.drop 18).take 6).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6b4 : (((KB6.drop 24)).all GB) = true := by decide +kernel
theorem d6B : (KB6.all GB) = true := by
  have h4 := d6b4
  have h3 : ((KB6.drop 18).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 18 6 d6b3 h4
  have h2 : ((KB6.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 12 6 d6b2 h3
  have h1 : ((KB6.drop 6).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB6 GB 6 6 d6b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB6 GB 6 d6b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u0 : ((KU6.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u1 : (((KU6.drop 3)).all GU) = true := by decide +kernel
theorem d6U : (KU6.all GU) = true := by
  have h1 := d6u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU6 GU 3 d6u0 h1
theorem piece6 : (((LL.drop 98).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S6 d6g d6B d6U
abbrev S7 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 99).take 1
abbrev KB7 : List PEqualNP.Outside.L_meta_131354_aux.St := S7.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU7 : List PEqualNP.Outside.L_meta_131354_aux.St := S7.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7g : (S7.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b0 : ((KB7.take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b1 : (((KB7.drop 11).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b2 : (((KB7.drop 22).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b3 : (((KB7.drop 33).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7b4 : (((KB7.drop 44)).all GB) = true := by decide +kernel
theorem d7B : (KB7.all GB) = true := by
  have h4 := d7b4
  have h3 : ((KB7.drop 33).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB7 GB 33 11 d7b3 h4
  have h2 : ((KB7.drop 22).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB7 GB 22 11 d7b2 h3
  have h1 : ((KB7.drop 11).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB7 GB 11 11 d7b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB7 GB 11 d7b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7u0 : ((KU7.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d7u1 : (((KU7.drop 3)).all GU) = true := by decide +kernel
theorem d7U : (KU7.all GU) = true := by
  have h1 := d7u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU7 GU 3 d7u0 h1
theorem piece7 : (((LL.drop 99).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S7 d7g d7B d7U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 100).take 1).all FF) = true := by decide +kernel
abbrev S9 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 101).take 1
abbrev KB9 : List PEqualNP.Outside.L_meta_131354_aux.St := S9.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU9 : List PEqualNP.Outside.L_meta_131354_aux.St := S9.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9g : (S9.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9b0 : ((KB9.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9b1 : (((KB9.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9b2 : (((KB9.drop 26).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9b3 : (((KB9.drop 39)).all GB) = true := by decide +kernel
theorem d9B : (KB9.all GB) = true := by
  have h3 := d9b3
  have h2 : ((KB9.drop 26).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB9 GB 26 13 d9b2 h3
  have h1 : ((KB9.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB9 GB 13 13 d9b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB9 GB 13 d9b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9u0 : ((KU9.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9u1 : (((KU9.drop 3)).all GU) = true := by decide +kernel
theorem d9U : (KU9.all GU) = true := by
  have h1 := d9u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU9 GU 3 d9u0 h1
theorem piece9 : (((LL.drop 101).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S9 d9g d9B d9U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 102).take 1).all FF) = true := by decide +kernel
abbrev S11 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 103).take 1
abbrev KB11 : List PEqualNP.Outside.L_meta_131354_aux.St := S11.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU11 : List PEqualNP.Outside.L_meta_131354_aux.St := S11.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11g : (S11.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11b0 : ((KB11.take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11b1 : (((KB11.drop 16).take 16).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11b2 : (((KB11.drop 32)).all GB) = true := by decide +kernel
theorem d11B : (KB11.all GB) = true := by
  have h2 := d11b2
  have h1 : ((KB11.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB11 GB 16 16 d11b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB11 GB 16 d11b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11u0 : ((KU11).all GU) = true := by decide +kernel
theorem d11U : (KU11.all GU) = true := d11u0
theorem piece11 : (((LL.drop 103).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S11 d11g d11B d11U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece12 : (((LL.drop 104).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece13 : (((LL.drop 105).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 106).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 107).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece16 : (((LL.drop 108).take 1).all FF) = true := by decide +kernel
abbrev S17 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 109).take 1
abbrev KB17 : List PEqualNP.Outside.L_meta_131354_aux.St := S17.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU17 : List PEqualNP.Outside.L_meta_131354_aux.St := S17.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17g : (S17.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b0 : ((KB17.take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b1 : (((KB17.drop 15).take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b2 : (((KB17.drop 30)).all GB) = true := by decide +kernel
theorem d17B : (KB17.all GB) = true := by
  have h2 := d17b2
  have h1 : ((KB17.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB17 GB 15 15 d17b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB17 GB 15 d17b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17u0 : ((KU17).all GU) = true := by decide +kernel
theorem d17U : (KU17.all GU) = true := d17u0
theorem piece17 : (((LL.drop 109).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S17 d17g d17B d17U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece18 : (((LL.drop 110).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece19 : (((LL.drop 111).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece20 : (((LL.drop 112).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 92).take 21).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true := by
  have h20 := piece20
  have h19 : (((LL.drop 111).take 2).all FF) = true := take_split LL FF 111 1 1 piece19 h20
  have h18 : (((LL.drop 110).take 3).all FF) = true := take_split LL FF 110 1 2 piece18 h19
  have h17 : (((LL.drop 109).take 4).all FF) = true := take_split LL FF 109 1 3 piece17 h18
  have h16 : (((LL.drop 108).take 5).all FF) = true := take_split LL FF 108 1 4 piece16 h17
  have h15 : (((LL.drop 107).take 6).all FF) = true := take_split LL FF 107 1 5 piece15 h16
  have h14 : (((LL.drop 106).take 7).all FF) = true := take_split LL FF 106 1 6 piece14 h15
  have h13 : (((LL.drop 105).take 8).all FF) = true := take_split LL FF 105 1 7 piece13 h14
  have h12 : (((LL.drop 104).take 9).all FF) = true := take_split LL FF 104 1 8 piece12 h13
  have h11 : (((LL.drop 103).take 10).all FF) = true := take_split LL FF 103 1 9 piece11 h12
  have h10 : (((LL.drop 102).take 11).all FF) = true := take_split LL FF 102 1 10 piece10 h11
  have h9 : (((LL.drop 101).take 12).all FF) = true := take_split LL FF 101 1 11 piece9 h10
  have h8 : (((LL.drop 100).take 13).all FF) = true := take_split LL FF 100 1 12 piece8 h9
  have h7 : (((LL.drop 99).take 14).all FF) = true := take_split LL FF 99 1 13 piece7 h8
  have h6 : (((LL.drop 98).take 15).all FF) = true := take_split LL FF 98 1 14 piece6 h7
  have h5 : (((LL.drop 97).take 16).all FF) = true := take_split LL FF 97 1 15 piece5 h6
  have h4 : (((LL.drop 96).take 17).all FF) = true := take_split LL FF 96 1 16 piece4 h5
  have h3 : (((LL.drop 95).take 18).all FF) = true := take_split LL FF 95 1 17 piece3 h4
  have h2 : (((LL.drop 94).take 19).all FF) = true := take_split LL FF 94 1 18 piece2 h3
  have h1 : (((LL.drop 93).take 20).all FF) = true := take_split LL FF 93 1 19 piece1 h2
  have h0 : (((LL.drop 92).take 21).all FF) = true := take_split LL FF 92 1 20 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_UB_92

theorem PEqualNP.Outside.L_lib_22379_part_UB_92 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 92).take 21).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_UB_92.whole

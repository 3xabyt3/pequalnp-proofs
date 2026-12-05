import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BB_40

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

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 40).take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 8).take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 16).take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b3 : (((KB0.drop 24)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h3 := d0b3
  have h2 : ((KB0.drop 16).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 16 8 d0b2 h3
  have h1 : ((KB0.drop 8).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 8 8 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 8 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u1 : (((KU0.drop 1)).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := by
  have h1 := d0u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU0 GU 1 d0u0 h1
theorem piece0 : (((LL.drop 40).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S0 d0g d0B d0U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 41).take 1).all FF) = true := by decide +kernel
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 42).take 1
abbrev KB2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2g : (S2.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b0 : ((KB2.take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b1 : (((KB2.drop 15).take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b2 : (((KB2.drop 30)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h2 := d2b2
  have h1 : ((KB2.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 15 15 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 15 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := d2u0
theorem piece2 : (((LL.drop 42).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S2 d2g d2B d2U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 43).take 1).all FF) = true := by decide +kernel
abbrev S4 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 44).take 1
abbrev KB4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4g : (S4.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b0 : ((KB4.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b1 : (((KB4.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b2 : (((KB4.drop 26)).all GB) = true := by decide +kernel
theorem d4B : (KB4.all GB) = true := by
  have h2 := d4b2
  have h1 : ((KB4.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 13 13 d4b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB4 GB 13 d4b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u0 : ((KU4).all GU) = true := by decide +kernel
theorem d4U : (KU4.all GU) = true := d4u0
theorem piece4 : (((LL.drop 44).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S4 d4g d4B d4U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 45).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece6 : (((LL.drop 46).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 47).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 48).take 1).all FF) = true := by decide +kernel
abbrev S9 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 49).take 1
abbrev KB9 : List PEqualNP.Outside.L_meta_131354_aux.St := S9.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU9 : List PEqualNP.Outside.L_meta_131354_aux.St := S9.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9g : (S9.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9b0 : ((KB9.take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9b1 : (((KB9.drop 8).take 8).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9b2 : (((KB9.drop 16)).all GB) = true := by decide +kernel
theorem d9B : (KB9.all GB) = true := by
  have h2 := d9b2
  have h1 : ((KB9.drop 8).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB9 GB 8 8 d9b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB9 GB 8 d9b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d9u0 : ((KU9).all GU) = true := by decide +kernel
theorem d9U : (KU9.all GU) = true := d9u0
theorem piece9 : (((LL.drop 49).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S9 d9g d9B d9U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 50).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 51).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece12 : (((LL.drop 52).take 1).all FF) = true := by decide +kernel
abbrev S13 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 53).take 1
abbrev KB13 : List PEqualNP.Outside.L_meta_131354_aux.St := S13.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU13 : List PEqualNP.Outside.L_meta_131354_aux.St := S13.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13g : (S13.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13b0 : ((KB13.take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13b1 : (((KB13.drop 12).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13b2 : (((KB13.drop 24)).all GB) = true := by decide +kernel
theorem d13B : (KB13.all GB) = true := by
  have h2 := d13b2
  have h1 : ((KB13.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB13 GB 12 12 d13b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB13 GB 12 d13b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13u0 : ((KU13).all GU) = true := by decide +kernel
theorem d13U : (KU13.all GU) = true := d13u0
theorem piece13 : (((LL.drop 53).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S13 d13g d13B d13U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 54).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 55).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece16 : (((LL.drop 56).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece17 : (((LL.drop 57).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece18 : (((LL.drop 58).take 1).all FF) = true := by decide +kernel
abbrev S19 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 59).take 1
abbrev KB19 : List PEqualNP.Outside.L_meta_131354_aux.St := S19.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU19 : List PEqualNP.Outside.L_meta_131354_aux.St := S19.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19g : (S19.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19b0 : ((KB19.take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19b1 : (((KB19.drop 15).take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19b2 : (((KB19.drop 30)).all GB) = true := by decide +kernel
theorem d19B : (KB19.all GB) = true := by
  have h2 := d19b2
  have h1 : ((KB19.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB19 GB 15 15 d19b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB19 GB 15 d19b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19u0 : ((KU19).all GU) = true := by decide +kernel
theorem d19U : (KU19.all GU) = true := d19u0
theorem piece19 : (((LL.drop 59).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S19 d19g d19B d19U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece20 : (((LL.drop 60).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece21 : (((LL.drop 61).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece22 : (((LL.drop 62).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece23 : (((LL.drop 63).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece24 : (((LL.drop 64).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece25 : (((LL.drop 65).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece26 : (((LL.drop 66).take 1).all FF) = true := by decide +kernel
abbrev S27 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 67).take 1
abbrev KB27 : List PEqualNP.Outside.L_meta_131354_aux.St := S27.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU27 : List PEqualNP.Outside.L_meta_131354_aux.St := S27.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27g : (S27.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27b0 : ((KB27.take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27b1 : (((KB27.drop 12).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27b2 : (((KB27.drop 24).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27b3 : (((KB27.drop 36)).all GB) = true := by decide +kernel
theorem d27B : (KB27.all GB) = true := by
  have h3 := d27b3
  have h2 : ((KB27.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB27 GB 24 12 d27b2 h3
  have h1 : ((KB27.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB27 GB 12 12 d27b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB27 GB 12 d27b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27u0 : ((KU27.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d27u1 : (((KU27.drop 1)).all GU) = true := by decide +kernel
theorem d27U : (KU27.all GU) = true := by
  have h1 := d27u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU27 GU 1 d27u0 h1
theorem piece27 : (((LL.drop 67).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S27 d27g d27B d27U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece28 : (((LL.drop 68).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece29 : (((LL.drop 70).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 40).take 31).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true := by
  have h29 := piece29
  have h28 : (((LL.drop 68).take 3).all FF) = true := take_split LL FF 68 2 1 piece28 h29
  have h27 : (((LL.drop 67).take 4).all FF) = true := take_split LL FF 67 1 3 piece27 h28
  have h26 : (((LL.drop 66).take 5).all FF) = true := take_split LL FF 66 1 4 piece26 h27
  have h25 : (((LL.drop 65).take 6).all FF) = true := take_split LL FF 65 1 5 piece25 h26
  have h24 : (((LL.drop 64).take 7).all FF) = true := take_split LL FF 64 1 6 piece24 h25
  have h23 : (((LL.drop 63).take 8).all FF) = true := take_split LL FF 63 1 7 piece23 h24
  have h22 : (((LL.drop 62).take 9).all FF) = true := take_split LL FF 62 1 8 piece22 h23
  have h21 : (((LL.drop 61).take 10).all FF) = true := take_split LL FF 61 1 9 piece21 h22
  have h20 : (((LL.drop 60).take 11).all FF) = true := take_split LL FF 60 1 10 piece20 h21
  have h19 : (((LL.drop 59).take 12).all FF) = true := take_split LL FF 59 1 11 piece19 h20
  have h18 : (((LL.drop 58).take 13).all FF) = true := take_split LL FF 58 1 12 piece18 h19
  have h17 : (((LL.drop 57).take 14).all FF) = true := take_split LL FF 57 1 13 piece17 h18
  have h16 : (((LL.drop 56).take 15).all FF) = true := take_split LL FF 56 1 14 piece16 h17
  have h15 : (((LL.drop 55).take 16).all FF) = true := take_split LL FF 55 1 15 piece15 h16
  have h14 : (((LL.drop 54).take 17).all FF) = true := take_split LL FF 54 1 16 piece14 h15
  have h13 : (((LL.drop 53).take 18).all FF) = true := take_split LL FF 53 1 17 piece13 h14
  have h12 : (((LL.drop 52).take 19).all FF) = true := take_split LL FF 52 1 18 piece12 h13
  have h11 : (((LL.drop 51).take 20).all FF) = true := take_split LL FF 51 1 19 piece11 h12
  have h10 : (((LL.drop 50).take 21).all FF) = true := take_split LL FF 50 1 20 piece10 h11
  have h9 : (((LL.drop 49).take 22).all FF) = true := take_split LL FF 49 1 21 piece9 h10
  have h8 : (((LL.drop 48).take 23).all FF) = true := take_split LL FF 48 1 22 piece8 h9
  have h7 : (((LL.drop 47).take 24).all FF) = true := take_split LL FF 47 1 23 piece7 h8
  have h6 : (((LL.drop 46).take 25).all FF) = true := take_split LL FF 46 1 24 piece6 h7
  have h5 : (((LL.drop 45).take 26).all FF) = true := take_split LL FF 45 1 25 piece5 h6
  have h4 : (((LL.drop 44).take 27).all FF) = true := take_split LL FF 44 1 26 piece4 h5
  have h3 : (((LL.drop 43).take 28).all FF) = true := take_split LL FF 43 1 27 piece3 h4
  have h2 : (((LL.drop 42).take 29).all FF) = true := take_split LL FF 42 1 28 piece2 h3
  have h1 : (((LL.drop 41).take 30).all FF) = true := take_split LL FF 41 1 29 piece1 h2
  have h0 : (((LL.drop 40).take 31).all FF) = true := take_split LL FF 40 1 30 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BB_40

theorem PEqualNP.Outside.L_lib_22379_part_BB_40 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 40).take 31).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BB_40.whole

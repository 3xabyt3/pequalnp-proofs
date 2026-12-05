import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BU_14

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

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 14).take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 12).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 24).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b3 : (((KB0.drop 36).take 12).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b4 : (((KB0.drop 48)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h4 := d0b4
  have h3 : ((KB0.drop 36).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 36 12 d0b3 h4
  have h2 : ((KB0.drop 24).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 24 12 d0b2 h3
  have h1 : ((KB0.drop 12).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 12 12 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 12 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0.take 6).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u1 : (((KU0.drop 6)).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := by
  have h1 := d0u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU0 GU 6 d0u0 h1
theorem piece0 : (((LL.drop 14).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S0 d0g d0B d0U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 15).take 1).all FF) = true := by decide +kernel
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 16).take 1
abbrev KB2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2g : (S2.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b0 : ((KB2.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b1 : (((KB2.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b2 : (((KB2.drop 28).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b3 : (((KB2.drop 42)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h3 := d2b3
  have h2 : ((KB2.drop 28).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 28 14 d2b2 h3
  have h1 : ((KB2.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 14 14 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 14 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u1 : (((KU2.drop 1)).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := by
  have h1 := d2u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU2 GU 1 d2u0 h1
theorem piece2 : (((LL.drop 16).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S2 d2g d2B d2U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 17).take 1).all FF) = true := by decide +kernel
abbrev S4 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 18).take 1
abbrev KB4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU4 : List PEqualNP.Outside.L_meta_131354_aux.St := S4.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4g : (S4.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b0 : ((KB4.take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b1 : (((KB4.drop 9).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b2 : (((KB4.drop 18).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b3 : (((KB4.drop 27).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b4 : (((KB4.drop 36).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b5 : (((KB4.drop 45).take 9).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4b6 : (((KB4.drop 54)).all GB) = true := by decide +kernel
theorem d4B : (KB4.all GB) = true := by
  have h6 := d4b6
  have h5 : ((KB4.drop 45).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 45 9 d4b5 h6
  have h4 : ((KB4.drop 36).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 36 9 d4b4 h5
  have h3 : ((KB4.drop 27).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 27 9 d4b3 h4
  have h2 : ((KB4.drop 18).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 18 9 d4b2 h3
  have h1 : ((KB4.drop 9).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB4 GB 9 9 d4b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB4 GB 9 d4b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u0 : ((KU4.take 5).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u1 : (((KU4.drop 5).take 5).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d4u2 : (((KU4.drop 10)).all GU) = true := by decide +kernel
theorem d4U : (KU4.all GU) = true := by
  have h2 := d4u2
  have h1 : ((KU4.drop 5).all GU) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KU4 GU 5 5 d4u1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU4 GU 5 d4u0 h1
theorem piece4 : (((LL.drop 18).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S4 d4g d4B d4U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 19).take 1).all FF) = true := by decide +kernel
abbrev S6 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 20).take 1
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
theorem d6u0 : ((KU6.take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d6u1 : (((KU6.drop 2)).all GU) = true := by decide +kernel
theorem d6U : (KU6.all GU) = true := by
  have h1 := d6u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU6 GU 2 d6u0 h1
theorem piece6 : (((LL.drop 20).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S6 d6g d6B d6U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 21).take 1).all FF) = true := by decide +kernel
abbrev S8 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 22).take 1
abbrev KB8 : List PEqualNP.Outside.L_meta_131354_aux.St := S8.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU8 : List PEqualNP.Outside.L_meta_131354_aux.St := S8.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8g : (S8.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b0 : ((KB8.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b1 : (((KB8.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b2 : (((KB8.drop 28).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8b3 : (((KB8.drop 42)).all GB) = true := by decide +kernel
theorem d8B : (KB8.all GB) = true := by
  have h3 := d8b3
  have h2 : ((KB8.drop 28).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB8 GB 28 14 d8b2 h3
  have h1 : ((KB8.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB8 GB 14 14 d8b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB8 GB 14 d8b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8u0 : ((KU8.take 4).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d8u1 : (((KU8.drop 4)).all GU) = true := by decide +kernel
theorem d8U : (KU8.all GU) = true := by
  have h1 := d8u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU8 GU 4 d8u0 h1
theorem piece8 : (((LL.drop 22).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S8 d8g d8B d8U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 23).take 1).all FF) = true := by decide +kernel
abbrev S10 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 24).take 1
abbrev KB10 : List PEqualNP.Outside.L_meta_131354_aux.St := S10.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU10 : List PEqualNP.Outside.L_meta_131354_aux.St := S10.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10g : (S10.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10b0 : ((KB10.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10b1 : (((KB10.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10b2 : (((KB10.drop 28).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10b3 : (((KB10.drop 42)).all GB) = true := by decide +kernel
theorem d10B : (KB10.all GB) = true := by
  have h3 := d10b3
  have h2 : ((KB10.drop 28).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB10 GB 28 14 d10b2 h3
  have h1 : ((KB10.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB10 GB 14 14 d10b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB10 GB 14 d10b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10u0 : ((KU10.take 2).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10u1 : (((KU10.drop 2)).all GU) = true := by decide +kernel
theorem d10U : (KU10.all GU) = true := by
  have h1 := d10u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU10 GU 2 d10u0 h1
theorem piece10 : (((LL.drop 24).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S10 d10g d10B d10U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 25).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 14).take 12).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true := by
  have h11 := piece11
  have h10 : (((LL.drop 24).take 2).all FF) = true := take_split LL FF 24 1 1 piece10 h11
  have h9 : (((LL.drop 23).take 3).all FF) = true := take_split LL FF 23 1 2 piece9 h10
  have h8 : (((LL.drop 22).take 4).all FF) = true := take_split LL FF 22 1 3 piece8 h9
  have h7 : (((LL.drop 21).take 5).all FF) = true := take_split LL FF 21 1 4 piece7 h8
  have h6 : (((LL.drop 20).take 6).all FF) = true := take_split LL FF 20 1 5 piece6 h7
  have h5 : (((LL.drop 19).take 7).all FF) = true := take_split LL FF 19 1 6 piece5 h6
  have h4 : (((LL.drop 18).take 8).all FF) = true := take_split LL FF 18 1 7 piece4 h5
  have h3 : (((LL.drop 17).take 9).all FF) = true := take_split LL FF 17 1 8 piece3 h4
  have h2 : (((LL.drop 16).take 10).all FF) = true := take_split LL FF 16 1 9 piece2 h3
  have h1 : (((LL.drop 15).take 11).all FF) = true := take_split LL FF 15 1 10 piece1 h2
  have h0 : (((LL.drop 14).take 12).all FF) = true := take_split LL FF 14 1 11 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BU_14

theorem PEqualNP.Outside.L_lib_22379_part_BU_14 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 14).take 12).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BU_14.whole

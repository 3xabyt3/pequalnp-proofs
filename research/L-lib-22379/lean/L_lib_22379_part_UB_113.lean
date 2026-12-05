import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_UB_113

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
theorem piece0 : (((LL.drop 113).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 114).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece2 : (((LL.drop 115).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 116).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece4 : (((LL.drop 117).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 118).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece6 : (((LL.drop 119).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 120).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 121).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 122).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 123).take 1).all FF) = true := by decide +kernel
abbrev S11 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 124).take 1
abbrev KB11 : List PEqualNP.Outside.L_meta_131354_aux.St := S11.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU11 : List PEqualNP.Outside.L_meta_131354_aux.St := S11.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11g : (S11.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11b0 : ((KB11.take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11b1 : (((KB11.drop 10).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11b2 : (((KB11.drop 20).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11b3 : (((KB11.drop 30)).all GB) = true := by decide +kernel
theorem d11B : (KB11.all GB) = true := by
  have h3 := d11b3
  have h2 : ((KB11.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB11 GB 20 10 d11b2 h3
  have h1 : ((KB11.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB11 GB 10 10 d11b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB11 GB 10 d11b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11u0 : ((KU11.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11u1 : (((KU11.drop 1)).all GU) = true := by decide +kernel
theorem d11U : (KU11.all GU) = true := by
  have h1 := d11u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU11 GU 1 d11u0 h1
theorem piece11 : (((LL.drop 124).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S11 d11g d11B d11U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece12 : (((LL.drop 125).take 1).all FF) = true := by decide +kernel
abbrev S13 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 126).take 1
abbrev KB13 : List PEqualNP.Outside.L_meta_131354_aux.St := S13.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU13 : List PEqualNP.Outside.L_meta_131354_aux.St := S13.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13g : (S13.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13b0 : ((KB13.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13b1 : (((KB13.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13b2 : (((KB13.drop 28).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13b3 : (((KB13.drop 42)).all GB) = true := by decide +kernel
theorem d13B : (KB13.all GB) = true := by
  have h3 := d13b3
  have h2 : ((KB13.drop 28).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB13 GB 28 14 d13b2 h3
  have h1 : ((KB13.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB13 GB 14 14 d13b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB13 GB 14 d13b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13u0 : ((KU13.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d13u1 : (((KU13.drop 3)).all GU) = true := by decide +kernel
theorem d13U : (KU13.all GU) = true := by
  have h1 := d13u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU13 GU 3 d13u0 h1
theorem piece13 : (((LL.drop 126).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S13 d13g d13B d13U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 127).take 1).all FF) = true := by decide +kernel
abbrev S15 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 128).take 1
abbrev KB15 : List PEqualNP.Outside.L_meta_131354_aux.St := S15.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU15 : List PEqualNP.Outside.L_meta_131354_aux.St := S15.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15g : (S15.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15b0 : ((KB15.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15b1 : (((KB15.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15b2 : (((KB15.drop 26).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15b3 : (((KB15.drop 39)).all GB) = true := by decide +kernel
theorem d15B : (KB15.all GB) = true := by
  have h3 := d15b3
  have h2 : ((KB15.drop 26).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB15 GB 26 13 d15b2 h3
  have h1 : ((KB15.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB15 GB 13 13 d15b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB15 GB 13 d15b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15u0 : ((KU15.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d15u1 : (((KU15.drop 1)).all GU) = true := by decide +kernel
theorem d15U : (KU15.all GU) = true := by
  have h1 := d15u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU15 GU 1 d15u0 h1
theorem piece15 : (((LL.drop 128).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S15 d15g d15B d15U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece16 : (((LL.drop 129).take 1).all FF) = true := by decide +kernel
abbrev S17 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 130).take 1
abbrev KB17 : List PEqualNP.Outside.L_meta_131354_aux.St := S17.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU17 : List PEqualNP.Outside.L_meta_131354_aux.St := S17.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17g : (S17.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b0 : ((KB17.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b1 : (((KB17.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b2 : (((KB17.drop 28).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17b3 : (((KB17.drop 42)).all GB) = true := by decide +kernel
theorem d17B : (KB17.all GB) = true := by
  have h3 := d17b3
  have h2 : ((KB17.drop 28).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB17 GB 28 14 d17b2 h3
  have h1 : ((KB17.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB17 GB 14 14 d17b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB17 GB 14 d17b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17u0 : ((KU17.take 3).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d17u1 : (((KU17.drop 3)).all GU) = true := by decide +kernel
theorem d17U : (KU17.all GU) = true := by
  have h1 := d17u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU17 GU 3 d17u0 h1
theorem piece17 : (((LL.drop 130).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S17 d17g d17B d17U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece18 : (((LL.drop 131).take 1).all FF) = true := by decide +kernel
abbrev S19 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 132).take 1
abbrev KB19 : List PEqualNP.Outside.L_meta_131354_aux.St := S19.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU19 : List PEqualNP.Outside.L_meta_131354_aux.St := S19.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19g : (S19.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19b0 : ((KB19.take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19b1 : (((KB19.drop 14).take 14).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19b2 : (((KB19.drop 28)).all GB) = true := by decide +kernel
theorem d19B : (KB19.all GB) = true := by
  have h2 := d19b2
  have h1 : ((KB19.drop 14).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB19 GB 14 14 d19b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB19 GB 14 d19b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d19u0 : ((KU19).all GU) = true := by decide +kernel
theorem d19U : (KU19.all GU) = true := d19u0
theorem piece19 : (((LL.drop 132).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 10 S19 d19g d19B d19U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece20 : (((LL.drop 133).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 113).take 21).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true := by
  have h20 := piece20
  have h19 : (((LL.drop 132).take 2).all FF) = true := take_split LL FF 132 1 1 piece19 h20
  have h18 : (((LL.drop 131).take 3).all FF) = true := take_split LL FF 131 1 2 piece18 h19
  have h17 : (((LL.drop 130).take 4).all FF) = true := take_split LL FF 130 1 3 piece17 h18
  have h16 : (((LL.drop 129).take 5).all FF) = true := take_split LL FF 129 1 4 piece16 h17
  have h15 : (((LL.drop 128).take 6).all FF) = true := take_split LL FF 128 1 5 piece15 h16
  have h14 : (((LL.drop 127).take 7).all FF) = true := take_split LL FF 127 1 6 piece14 h15
  have h13 : (((LL.drop 126).take 8).all FF) = true := take_split LL FF 126 1 7 piece13 h14
  have h12 : (((LL.drop 125).take 9).all FF) = true := take_split LL FF 125 1 8 piece12 h13
  have h11 : (((LL.drop 124).take 10).all FF) = true := take_split LL FF 124 1 9 piece11 h12
  have h10 : (((LL.drop 123).take 11).all FF) = true := take_split LL FF 123 1 10 piece10 h11
  have h9 : (((LL.drop 122).take 12).all FF) = true := take_split LL FF 122 1 11 piece9 h10
  have h8 : (((LL.drop 121).take 13).all FF) = true := take_split LL FF 121 1 12 piece8 h9
  have h7 : (((LL.drop 120).take 14).all FF) = true := take_split LL FF 120 1 13 piece7 h8
  have h6 : (((LL.drop 119).take 15).all FF) = true := take_split LL FF 119 1 14 piece6 h7
  have h5 : (((LL.drop 118).take 16).all FF) = true := take_split LL FF 118 1 15 piece5 h6
  have h4 : (((LL.drop 117).take 17).all FF) = true := take_split LL FF 117 1 16 piece4 h5
  have h3 : (((LL.drop 116).take 18).all FF) = true := take_split LL FF 116 1 17 piece3 h4
  have h2 : (((LL.drop 115).take 19).all FF) = true := take_split LL FF 115 1 18 piece2 h3
  have h1 : (((LL.drop 114).take 20).all FF) = true := take_split LL FF 114 1 19 piece1 h2
  have h0 : (((LL.drop 113).take 21).all FF) = true := take_split LL FF 113 1 20 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_UB_113

theorem PEqualNP.Outside.L_lib_22379_part_UB_113 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 113).take 21).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 11 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_UB_113.whole

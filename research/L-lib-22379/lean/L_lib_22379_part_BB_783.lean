import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BB_783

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

abbrev S0 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 783).take 1
abbrev KB0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU0 : List PEqualNP.Outside.L_meta_131354_aux.St := S0.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0g : (S0.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b0 : ((KB0.take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b1 : (((KB0.drop 11).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0b2 : (((KB0.drop 22)).all GB) = true := by decide +kernel
theorem d0B : (KB0.all GB) = true := by
  have h2 := d0b2
  have h1 : ((KB0.drop 11).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB0 GB 11 11 d0b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB0 GB 11 d0b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d0u0 : ((KU0).all GU) = true := by decide +kernel
theorem d0U : (KU0.all GU) = true := d0u0
theorem piece0 : (((LL.drop 783).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S0 d0g d0B d0U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 784).take 1).all FF) = true := by decide +kernel
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 785).take 1
abbrev KB2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2g : (S2.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b0 : ((KB2.take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b1 : (((KB2.drop 10).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b2 : (((KB2.drop 20).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b3 : (((KB2.drop 30)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h3 := d2b3
  have h2 : ((KB2.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 20 10 d2b2 h3
  have h1 : ((KB2.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 10 10 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 10 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u1 : (((KU2.drop 1)).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := by
  have h1 := d2u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU2 GU 1 d2u0 h1
theorem piece2 : (((LL.drop 785).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S2 d2g d2B d2U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 786).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece4 : (((LL.drop 787).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece5 : (((LL.drop 788).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece6 : (((LL.drop 790).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 792).take 3).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 795).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 797).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 799).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 801).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece12 : (((LL.drop 802).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece13 : (((LL.drop 804).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece14 : (((LL.drop 805).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 806).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece16 : (((LL.drop 807).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece17 : (((LL.drop 809).take 1).all FF) = true := by decide +kernel
abbrev S18 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 810).take 1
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
theorem piece18 : (((LL.drop 810).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S18 d18g d18B d18U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece19 : (((LL.drop 811).take 1).all FF) = true := by decide +kernel
abbrev S20 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 812).take 1
abbrev KB20 : List PEqualNP.Outside.L_meta_131354_aux.St := S20.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU20 : List PEqualNP.Outside.L_meta_131354_aux.St := S20.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20g : (S20.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b0 : ((KB20.take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b1 : (((KB20.drop 11).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b2 : (((KB20.drop 22).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b3 : (((KB20.drop 33)).all GB) = true := by decide +kernel
theorem d20B : (KB20.all GB) = true := by
  have h3 := d20b3
  have h2 : ((KB20.drop 22).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB20 GB 22 11 d20b2 h3
  have h1 : ((KB20.drop 11).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB20 GB 11 11 d20b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB20 GB 11 d20b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20u0 : ((KU20.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20u1 : (((KU20.drop 1)).all GU) = true := by decide +kernel
theorem d20U : (KU20.all GU) = true := by
  have h1 := d20u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU20 GU 1 d20u0 h1
theorem piece20 : (((LL.drop 812).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S20 d20g d20B d20U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece21 : (((LL.drop 813).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece22 : (((LL.drop 814).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece23 : (((LL.drop 815).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece24 : (((LL.drop 816).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece25 : (((LL.drop 817).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece26 : (((LL.drop 818).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece27 : (((LL.drop 819).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece28 : (((LL.drop 820).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece29 : (((LL.drop 821).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece30 : (((LL.drop 822).take 1).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 783).take 40).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true := by
  have h30 := piece30
  have h29 : (((LL.drop 821).take 2).all FF) = true := take_split LL FF 821 1 1 piece29 h30
  have h28 : (((LL.drop 820).take 3).all FF) = true := take_split LL FF 820 1 2 piece28 h29
  have h27 : (((LL.drop 819).take 4).all FF) = true := take_split LL FF 819 1 3 piece27 h28
  have h26 : (((LL.drop 818).take 5).all FF) = true := take_split LL FF 818 1 4 piece26 h27
  have h25 : (((LL.drop 817).take 6).all FF) = true := take_split LL FF 817 1 5 piece25 h26
  have h24 : (((LL.drop 816).take 7).all FF) = true := take_split LL FF 816 1 6 piece24 h25
  have h23 : (((LL.drop 815).take 8).all FF) = true := take_split LL FF 815 1 7 piece23 h24
  have h22 : (((LL.drop 814).take 9).all FF) = true := take_split LL FF 814 1 8 piece22 h23
  have h21 : (((LL.drop 813).take 10).all FF) = true := take_split LL FF 813 1 9 piece21 h22
  have h20 : (((LL.drop 812).take 11).all FF) = true := take_split LL FF 812 1 10 piece20 h21
  have h19 : (((LL.drop 811).take 12).all FF) = true := take_split LL FF 811 1 11 piece19 h20
  have h18 : (((LL.drop 810).take 13).all FF) = true := take_split LL FF 810 1 12 piece18 h19
  have h17 : (((LL.drop 809).take 14).all FF) = true := take_split LL FF 809 1 13 piece17 h18
  have h16 : (((LL.drop 807).take 16).all FF) = true := take_split LL FF 807 2 14 piece16 h17
  have h15 : (((LL.drop 806).take 17).all FF) = true := take_split LL FF 806 1 16 piece15 h16
  have h14 : (((LL.drop 805).take 18).all FF) = true := take_split LL FF 805 1 17 piece14 h15
  have h13 : (((LL.drop 804).take 19).all FF) = true := take_split LL FF 804 1 18 piece13 h14
  have h12 : (((LL.drop 802).take 21).all FF) = true := take_split LL FF 802 2 19 piece12 h13
  have h11 : (((LL.drop 801).take 22).all FF) = true := take_split LL FF 801 1 21 piece11 h12
  have h10 : (((LL.drop 799).take 24).all FF) = true := take_split LL FF 799 2 22 piece10 h11
  have h9 : (((LL.drop 797).take 26).all FF) = true := take_split LL FF 797 2 24 piece9 h10
  have h8 : (((LL.drop 795).take 28).all FF) = true := take_split LL FF 795 2 26 piece8 h9
  have h7 : (((LL.drop 792).take 31).all FF) = true := take_split LL FF 792 3 28 piece7 h8
  have h6 : (((LL.drop 790).take 33).all FF) = true := take_split LL FF 790 2 31 piece6 h7
  have h5 : (((LL.drop 788).take 35).all FF) = true := take_split LL FF 788 2 33 piece5 h6
  have h4 : (((LL.drop 787).take 36).all FF) = true := take_split LL FF 787 1 35 piece4 h5
  have h3 : (((LL.drop 786).take 37).all FF) = true := take_split LL FF 786 1 36 piece3 h4
  have h2 : (((LL.drop 785).take 38).all FF) = true := take_split LL FF 785 1 37 piece2 h3
  have h1 : (((LL.drop 784).take 39).all FF) = true := take_split LL FF 784 1 38 piece1 h2
  have h0 : (((LL.drop 783).take 40).all FF) = true := take_split LL FF 783 1 39 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BB_783

theorem PEqualNP.Outside.L_lib_22379_part_BB_783 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 783).take 40).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BB_783.whole

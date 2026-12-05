import PEqualNP.Outside.L_meta_131354


namespace PEqualNP.Outside.L_lib_22379_part_BB_382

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
theorem piece0 : (((LL.drop 382).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece1 : (((LL.drop 383).take 1).all FF) = true := by decide +kernel
abbrev S2 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 384).take 1
abbrev KB2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU2 : List PEqualNP.Outside.L_meta_131354_aux.St := S2.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2g : (S2.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b0 : ((KB2.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b1 : (((KB2.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2b2 : (((KB2.drop 26)).all GB) = true := by decide +kernel
theorem d2B : (KB2.all GB) = true := by
  have h2 := d2b2
  have h1 : ((KB2.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB2 GB 13 13 d2b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB2 GB 13 d2b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d2u0 : ((KU2).all GU) = true := by decide +kernel
theorem d2U : (KU2.all GU) = true := d2u0
theorem piece2 : (((LL.drop 384).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S2 d2g d2B d2U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece3 : (((LL.drop 385).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece4 : (((LL.drop 386).take 2).all FF) = true := by decide +kernel
abbrev S5 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 388).take 1
abbrev KB5 : List PEqualNP.Outside.L_meta_131354_aux.St := S5.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU5 : List PEqualNP.Outside.L_meta_131354_aux.St := S5.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5g : (S5.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b0 : ((KB5.take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b1 : (((KB5.drop 10).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b2 : (((KB5.drop 20).take 10).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5b3 : (((KB5.drop 30)).all GB) = true := by decide +kernel
theorem d5B : (KB5.all GB) = true := by
  have h3 := d5b3
  have h2 : ((KB5.drop 20).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB5 GB 20 10 d5b2 h3
  have h1 : ((KB5.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB5 GB 10 10 d5b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB5 GB 10 d5b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5u0 : ((KU5.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d5u1 : (((KU5.drop 1)).all GU) = true := by decide +kernel
theorem d5U : (KU5.all GU) = true := by
  have h1 := d5u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU5 GU 1 d5u0 h1
theorem piece5 : (((LL.drop 388).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S5 d5g d5B d5U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece6 : (((LL.drop 389).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece7 : (((LL.drop 390).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece8 : (((LL.drop 391).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece9 : (((LL.drop 392).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece10 : (((LL.drop 393).take 2).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece11 : (((LL.drop 395).take 2).all FF) = true := by decide +kernel
abbrev S12 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 397).take 1
abbrev KB12 : List PEqualNP.Outside.L_meta_131354_aux.St := S12.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU12 : List PEqualNP.Outside.L_meta_131354_aux.St := S12.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12g : (S12.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12b0 : ((KB12.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12b1 : (((KB12.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12b2 : (((KB12.drop 26).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12b3 : (((KB12.drop 39)).all GB) = true := by decide +kernel
theorem d12B : (KB12.all GB) = true := by
  have h3 := d12b3
  have h2 : ((KB12.drop 26).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB12 GB 26 13 d12b2 h3
  have h1 : ((KB12.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB12 GB 13 13 d12b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB12 GB 13 d12b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12u0 : ((KU12.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d12u1 : (((KU12.drop 1)).all GU) = true := by decide +kernel
theorem d12U : (KU12.all GU) = true := by
  have h1 := d12u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU12 GU 1 d12u0 h1
theorem piece12 : (((LL.drop 397).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S12 d12g d12B d12U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece13 : (((LL.drop 398).take 1).all FF) = true := by decide +kernel
abbrev S14 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 399).take 1
abbrev KB14 : List PEqualNP.Outside.L_meta_131354_aux.St := S14.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU14 : List PEqualNP.Outside.L_meta_131354_aux.St := S14.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14g : (S14.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14b0 : ((KB14.take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14b1 : (((KB14.drop 15).take 15).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14b2 : (((KB14.drop 30)).all GB) = true := by decide +kernel
theorem d14B : (KB14.all GB) = true := by
  have h2 := d14b2
  have h1 : ((KB14.drop 15).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB14 GB 15 15 d14b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB14 GB 15 d14b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d14u0 : ((KU14).all GU) = true := by decide +kernel
theorem d14U : (KU14.all GU) = true := d14u0
theorem piece14 : (((LL.drop 399).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S14 d14g d14B d14U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece15 : (((LL.drop 400).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece16 : (((LL.drop 401).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece17 : (((LL.drop 402).take 1).all FF) = true := by decide +kernel
abbrev S18 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 403).take 1
abbrev KB18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU18 : List PEqualNP.Outside.L_meta_131354_aux.St := S18.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18g : (S18.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b0 : ((KB18.take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b1 : (((KB18.drop 5).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b2 : (((KB18.drop 10).take 5).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18b3 : (((KB18.drop 15)).all GB) = true := by decide +kernel
theorem d18B : (KB18.all GB) = true := by
  have h3 := d18b3
  have h2 : ((KB18.drop 10).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB18 GB 10 5 d18b2 h3
  have h1 : ((KB18.drop 5).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB18 GB 5 5 d18b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB18 GB 5 d18b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18u0 : ((KU18.take 1).all GU) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d18u1 : (((KU18.drop 1)).all GU) = true := by decide +kernel
theorem d18U : (KU18.all GU) = true := by
  have h1 := d18u1
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KU18 GU 1 d18u0 h1
theorem piece18 : (((LL.drop 403).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S18 d18g d18B d18U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece19 : (((LL.drop 404).take 1).all FF) = true := by decide +kernel
abbrev S20 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 405).take 1
abbrev KB20 : List PEqualNP.Outside.L_meta_131354_aux.St := S20.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU20 : List PEqualNP.Outside.L_meta_131354_aux.St := S20.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20g : (S20.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b0 : ((KB20.take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b1 : (((KB20.drop 13).take 13).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20b2 : (((KB20.drop 26)).all GB) = true := by decide +kernel
theorem d20B : (KB20.all GB) = true := by
  have h2 := d20b2
  have h1 : ((KB20.drop 13).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB20 GB 13 13 d20b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB20 GB 13 d20b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d20u0 : ((KU20).all GU) = true := by decide +kernel
theorem d20U : (KU20.all GU) = true := d20u0
theorem piece20 : (((LL.drop 405).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S20 d20g d20B d20U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece21 : (((LL.drop 406).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece22 : (((LL.drop 407).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece23 : (((LL.drop 408).take 1).all FF) = true := by decide +kernel
abbrev S24 : List PEqualNP.Outside.L_meta_131354_aux.St := (LL.drop 409).take 1
abbrev KB24 : List PEqualNP.Outside.L_meta_131354_aux.St := S24.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
abbrev KU24 : List PEqualNP.Outside.L_meta_131354_aux.St := S24.flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLU 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24g : (S24.all (fun s => !PEqualNP.Outside.L_meta_131354_aux.isGoalW 18446603901155902855 s.ws)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24b0 : ((KB24.take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24b1 : (((KB24.drop 11).take 11).all GB) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24b2 : (((KB24.drop 22)).all GB) = true := by decide +kernel
theorem d24B : (KB24.all GB) = true := by
  have h2 := d24b2
  have h1 : ((KB24.drop 11).all GB) = true := PEqualNP.Outside.L_meta_131354_aux.all_next KB24 GB 11 11 d24b1 h2
  exact PEqualNP.Outside.L_meta_131354_aux.all_first KB24 GB 11 d24b0 h1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d24u0 : ((KU24).all GU) = true := by decide +kernel
theorem d24U : (KU24.all GU) = true := d24u0
theorem piece24 : (((LL.drop 409).take 1).all FF) = true :=
  one_level 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 7 11 S24 d24g d24B d24U
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece25 : (((LL.drop 410).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece26 : (((LL.drop 411).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece27 : (((LL.drop 412).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece28 : (((LL.drop 413).take 1).all FF) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem piece29 : (((LL.drop 414).take 2).all FF) = true := by decide +kernel

theorem whole : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 382).take 34).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true := by
  have h29 := piece29
  have h28 : (((LL.drop 413).take 3).all FF) = true := take_split LL FF 413 1 2 piece28 h29
  have h27 : (((LL.drop 412).take 4).all FF) = true := take_split LL FF 412 1 3 piece27 h28
  have h26 : (((LL.drop 411).take 5).all FF) = true := take_split LL FF 411 1 4 piece26 h27
  have h25 : (((LL.drop 410).take 6).all FF) = true := take_split LL FF 410 1 5 piece25 h26
  have h24 : (((LL.drop 409).take 7).all FF) = true := take_split LL FF 409 1 6 piece24 h25
  have h23 : (((LL.drop 408).take 8).all FF) = true := take_split LL FF 408 1 7 piece23 h24
  have h22 : (((LL.drop 407).take 9).all FF) = true := take_split LL FF 407 1 8 piece22 h23
  have h21 : (((LL.drop 406).take 10).all FF) = true := take_split LL FF 406 1 9 piece21 h22
  have h20 : (((LL.drop 405).take 11).all FF) = true := take_split LL FF 405 1 10 piece20 h21
  have h19 : (((LL.drop 404).take 12).all FF) = true := take_split LL FF 404 1 11 piece19 h20
  have h18 : (((LL.drop 403).take 13).all FF) = true := take_split LL FF 403 1 12 piece18 h19
  have h17 : (((LL.drop 402).take 14).all FF) = true := take_split LL FF 402 1 13 piece17 h18
  have h16 : (((LL.drop 401).take 15).all FF) = true := take_split LL FF 401 1 14 piece16 h17
  have h15 : (((LL.drop 400).take 16).all FF) = true := take_split LL FF 400 1 15 piece15 h16
  have h14 : (((LL.drop 399).take 17).all FF) = true := take_split LL FF 399 1 16 piece14 h15
  have h13 : (((LL.drop 398).take 18).all FF) = true := take_split LL FF 398 1 17 piece13 h14
  have h12 : (((LL.drop 397).take 19).all FF) = true := take_split LL FF 397 1 18 piece12 h13
  have h11 : (((LL.drop 395).take 21).all FF) = true := take_split LL FF 395 2 19 piece11 h12
  have h10 : (((LL.drop 393).take 23).all FF) = true := take_split LL FF 393 2 21 piece10 h11
  have h9 : (((LL.drop 392).take 24).all FF) = true := take_split LL FF 392 1 23 piece9 h10
  have h8 : (((LL.drop 391).take 25).all FF) = true := take_split LL FF 391 1 24 piece8 h9
  have h7 : (((LL.drop 390).take 26).all FF) = true := take_split LL FF 390 1 25 piece7 h8
  have h6 : (((LL.drop 389).take 27).all FF) = true := take_split LL FF 389 1 26 piece6 h7
  have h5 : (((LL.drop 388).take 28).all FF) = true := take_split LL FF 388 1 27 piece5 h6
  have h4 : (((LL.drop 386).take 30).all FF) = true := take_split LL FF 386 2 28 piece4 h5
  have h3 : (((LL.drop 385).take 31).all FF) = true := take_split LL FF 385 1 30 piece3 h4
  have h2 : (((LL.drop 384).take 32).all FF) = true := take_split LL FF 384 1 31 piece2 h3
  have h1 : (((LL.drop 383).take 33).all FF) = true := take_split LL FF 383 1 32 piece1 h2
  have h0 : (((LL.drop 382).take 34).all FF) = true := take_split LL FF 382 1 33 piece0 h1
  exact h0

end PEqualNP.Outside.L_lib_22379_part_BB_382

theorem PEqualNP.Outside.L_lib_22379_part_BB_382 : (((((PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 11 (⟨0, 0, (([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List ℕ).map (PEqualNP.Outside.L_meta_131354_aux.mkW (PEqualNP.Outside.L_meta_131354_aux.mkPairs 18446744073709551615 18446603901155902855 (List.range 64)) []))⟩ : PEqualNP.Outside.L_meta_131354_aux.St)).flatMap (PEqualNP.Outside.L_meta_131354_aux.kidsLB 18446744073709551615 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10)).drop 382).take 34).all (fun s : PEqualNP.Outside.L_meta_131354_aux.St => !PEqualNP.Outside.L_meta_131354_aux.noptF 18446744073709551615 18446603901155902855 140172553648760 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 10 12 s.ls s.pz s.ws)) = true :=
  PEqualNP.Outside.L_lib_22379_part_BB_382.whole

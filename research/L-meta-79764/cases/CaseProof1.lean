import PEqualNP.Outside.L_meta_45600
namespace CaseProof1
open PEqualNP.Outside.L_meta_45600
theorem emB (b : Bool) : true = (b || !b) := by cases b <;> rfl
theorem splitD (b d : Bool) : b = (((d == false) && b) || ((d == true) && b)) := by cases d <;> cases b <;> rfl
theorem splitC (r c : Bool) : r = ((r && c) || (r && !c)) := by cases r <;> cases c <;> rfl
theorem topUnionP (rk : ℕ) {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w)) (M : Bool) (P2 : Bool → ℕ → ℕ → Bool)
    (l m g K H ph k t z : ℕ) (v : List W) :
    (BinarySearch.binaryTop2 rk A M P2 l m g K H ph k t z v || BinarySearch.binaryTop2 rk B M P2 l m g K H ph k t z v) =
      BinarySearch.binaryTop2 rk U M P2 l m g K H ph k t z v := by
  simp only [BinarySearch.binaryTop2, BinarySearch.combineChoice, BinarySearch.testUnion, Bool.or_self, BinarySearch.orFlag,
    BinarySearch.binaryNode_union rk h]
theorem checkUnionP (rk : ℕ) {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w)) (M : Bool) (P2 : Bool → ℕ → ℕ → Bool)
    (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    (BinarySearch.binaryCheck2 rk A M P2 E Q Z K t H ph || BinarySearch.binaryCheck2 rk B M P2 E Q Z K t H ph) =
      BinarySearch.binaryCheck2 rk U M P2 E Q Z K t H ph := by
  have hs : ∀ l m g b p v, (BinarySearch.binaryStart2 rk A M P2 l m g b K t p H ph v || BinarySearch.binaryStart2 rk B M P2 l m g b K t p H ph v) =
      BinarySearch.binaryStart2 rk U M P2 l m g b K t p H ph v := fun l m g b p v => by
    unfold BinarySearch.binaryStart2; simp only [BinarySearch.combineChoice, Bool.or_self]
    cases hasP p v; rfl; cases Nat.ble v.length (Nat.sub (Nat.succ K) t); rfl
    simp only [child, BinarySearch.combineChoice, Bool.or_self, st_eq, topUnionP rk h]
  unfold BinarySearch.binaryCheck2; simp only [frc_eq, stR_eq, st_eq, BinarySearch.subUnion]; congr 1; funext r; exact hs _ _ _ _ _ r
theorem joinP {M : Bool} {P2 : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h0 : BinarySearch.binaryCheck2 rkDef (fun d => d == false) M P2 E Q Z K t H ph = false)
    (h1 : BinarySearch.binaryCheck2 rkDef (fun d => d == true) M P2 E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef (fun _ => true) M P2 E Q Z K t H ph = false := by
  rw [← checkUnionP rkDef (U := fun _ => true) (A := fun d => d == false) (B := fun d => d == true) (fun w => by cases w <;> rfl) M P2 E Q Z K t H ph, h0, h1]; rfl
theorem joinD {P : Bool → Bool} {Qf : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h0 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => (d == false) && Qf d x y) E Q Z K t H ph = false)
    (h1 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => (d == true) && Qf d x y) E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false Qf E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) (U := Qf) rfl (fun d x y => splitD (Qf d x y) d) h0 h1
theorem joinOr {P : Bool → Bool} {A B : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (ha : BinarySearch.binaryCheck2 rkDef P false A E Q Z K t H ph = false)
    (hb : BinarySearch.binaryCheck2 rkDef P false B E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false (fun d x y => A d x y || B d x y) E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) rfl (fun _ _ _ => rfl) ha hb
theorem joinSplit {P : Bool → Bool} {R C : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h1 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => R d x y && C d x y) E Q Z K t H ph = false)
    (h2 : BinarySearch.binaryCheck2 rkDef P false (fun d x y => R d x y && !(C d x y)) E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false R E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) (U := R) rfl (fun d x y => splitC (R d x y) (C d x y)) h1 h2
theorem joinEm {P : Bool → Bool} {A : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (h : BinarySearch.binaryCheck2 rkDef P false A E Q Z K t H ph = false)
    (hl : BinarySearch.binaryCheck2 rkDef P false (fun d x y => !(A d x y)) E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P false (fun _ _ _ => true) E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := false) (U := fun _ _ _ => true) rfl (fun d x y => emB (A d x y)) h hl
theorem joinUnary {P : Bool → Bool} {A : Bool → ℕ → ℕ → Bool} {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (hu : BinarySearch.binaryCheck2 rkDef P true (fun _ _ _ => false) E Q Z K t H ph = false)
    (h : BinarySearch.binaryCheck2 rkDef P false A E Q Z K t H ph = false) :
    BinarySearch.binaryCheck2 rkDef P true A E Q Z K t H ph = false :=
  BinarySearch.bc2Join (M := true) (M1 := true) (M2 := false) (U := A) rfl (fun _ _ _ => rfl) hu h
theorem toChk {H : ℕ}
    (h : BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ _ _ => true) [] (pr cut3 0) 0 13 0 H 1 = false) :
    BinarySearch.chk [] (pr cut3 0) 0 13 0 H 1 = false :=
  ((BinarySearch.binaryCheck_all [] (pr cut3 0) 0 13 0 H 1).symm.trans
    ((BinarySearch.binaryCheck2_all rkDef (fun _ => true) [] (pr cut3 0) 0 12 0 H 1).symm.trans h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c02_or_or : BinarySearch.binaryCheck2 rkDef (fun d => d == true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c02_and : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == false) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c02_or_and : BinarySearch.binaryCheck2 rkDef (fun d => d == false) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
theorem k1_0_c02_or : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinP k1_0_c02_or_and k1_0_c02_or_or
theorem k1_0_c02 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinD k1_0_c02_and k1_0_c02_or
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c04_and : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == false) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c04_or_and : BinarySearch.binaryCheck2 rkDef (fun d => d == false) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c04_or_or : BinarySearch.binaryCheck2 rkDef (fun d => d == true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
theorem k1_0_c04_or : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinP k1_0_c04_or_and k1_0_c04_or_or
theorem k1_0_c04 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinD k1_0_c04_and k1_0_c04_or
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c06 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c16 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 853966)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c23_and : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == false) && (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c23_or : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
theorem k1_0_c23 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinD k1_0_c23_and k1_0_c23_or
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c34_and : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == false) && (((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c34_or : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
theorem k1_0_c34 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinD k1_0_c34_and k1_0_c34_or
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c46_and : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == false) && ((((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 354147))))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c46_or : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == true) && ((((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 354147))))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
theorem k1_0_c46 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 354147)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinD k1_0_c46_and k1_0_c46_or
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c13 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_c56 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 114961)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1_0_unary : BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ _ _ => false) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := by decide +kernel
theorem k1_0_stmt : BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 445830))) || (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 853966))) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 354147))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 114961)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false := joinUnary k1_0_unary (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr k1_0_c02 k1_0_c04) k1_0_c06) k1_0_c16) k1_0_c23) k1_0_c34) k1_0_c46) k1_0_c13) k1_0_c56)
theorem case1 : (BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 445830))) || (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 853966))) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 354147))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 318238) || (Nat.beq (Nat.mod x 1000003) 318238 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 981558) || (Nat.beq (Nat.mod x 1000003) 981558 && Nat.beq (Nat.mod y 1000003) 114961)))) [] (pr cut3 0) 0 13 0 (2 ^ 32) 1 = false) := k1_0_stmt
end CaseProof1

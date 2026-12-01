import PEqualNP.Outside.L_meta_45600
namespace CaseProof10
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
theorem k10_0_c01 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 853966) || (Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c02 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c03 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c04 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c05 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c06 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c12 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c13 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c14 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c15 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c16 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 853966)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c23 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c24_and : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == false) && (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c24_or_and : BinarySearch.binaryCheck2 rkDef (fun d => d == false) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c24_or_or : BinarySearch.binaryCheck2 rkDef (fun d => d == true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
theorem k10_0_c24_or : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (d == true) && (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := joinP k10_0_c24_or_and k10_0_c24_or_or
theorem k10_0_c24 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := joinD k10_0_c24_and k10_0_c24_or
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c25 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 778188))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c26 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c34 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c35 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 118539))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c36 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 118539)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 118539)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c45 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 354147))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c46 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 354147)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_c56 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 114961)))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_unary : BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ _ _ => false) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_0_left : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => !(((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 853966) || (Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 445830))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 853966)) || (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 853966))) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 778188)) || (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 778188))) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 118539)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 118539))) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 354147)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 354147))) || (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 3307) || (Nat.beq (Nat.mod x 1000003) 3307 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 969198) || (Nat.beq (Nat.mod x 1000003) 969198 && Nat.beq (Nat.mod y 1000003) 114961))))) [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := by decide +kernel
theorem k10_0_stmt : BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false := toChk (joinUnary k10_0_unary (joinEm (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr k10_0_c01 k10_0_c02) k10_0_c03) k10_0_c04) k10_0_c05) k10_0_c06) k10_0_c12) k10_0_c13) k10_0_c14) k10_0_c15) k10_0_c16) k10_0_c23) k10_0_c24) k10_0_c25) k10_0_c26) k10_0_c34) k10_0_c35) k10_0_c36) k10_0_c45) k10_0_c46) k10_0_c56) k10_0_left))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c01 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 853966) || (Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c02 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c03 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c04 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c05 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 445830))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c06 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 445830)))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c12 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c13 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c14 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c15 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 853966))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c16 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 853966)))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c23 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c24 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c25 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 778188))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c26 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 778188)))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c34 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c35 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 118539))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c36 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 118539)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 118539)))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c45 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 354147))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c46 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 354147)))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_c56 : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 114961)))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_unary : BinarySearch.binaryCheck2 rkDef (fun _ => true) true (fun _ _ _ => false) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10_1_left : BinarySearch.binaryCheck2 rkDef (fun _ => true) false (fun d x y => !(((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 853966) || (Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 445830)) || (((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 445830)) || ((Nat.beq (Nat.mod x 1000003) 445830 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 445830))) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 778188) || (Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 853966)) || (((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 853966)) || ((Nat.beq (Nat.mod x 1000003) 853966 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 853966))) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 118539) || (Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 778188)) || (((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 778188)) || ((Nat.beq (Nat.mod x 1000003) 778188 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 778188))) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 354147) || (Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 118539)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 118539)) || (((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 118539)) || ((Nat.beq (Nat.mod x 1000003) 118539 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 118539))) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 114961) || (Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 354147)) || (((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 354147)) || ((Nat.beq (Nat.mod x 1000003) 354147 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 354147))) || (((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 301659) || (Nat.beq (Nat.mod x 1000003) 301659 && Nat.beq (Nat.mod y 1000003) 114961)) || ((Nat.beq (Nat.mod x 1000003) 114961 && Nat.beq (Nat.mod y 1000003) 667268) || (Nat.beq (Nat.mod x 1000003) 667268 && Nat.beq (Nat.mod y 1000003) 114961))))) [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := by decide +kernel
theorem k10_1_stmt : BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false := toChk (joinUnary k10_1_unary (joinEm (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr (joinOr k10_1_c01 k10_1_c02) k10_1_c03) k10_1_c04) k10_1_c05) k10_1_c06) k10_1_c12) k10_1_c13) k10_1_c14) k10_1_c15) k10_1_c16) k10_1_c23) k10_1_c24) k10_1_c25) k10_1_c26) k10_1_c34) k10_1_c35) k10_1_c36) k10_1_c45) k10_1_c46) k10_1_c56) k10_1_left))
theorem case10 : (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 21) 1 = false) ∧ (BinarySearch.chk [] (pr cut3 0) 0 13 0 (2 ^ 15) 1 = false) := ⟨k10_0_stmt, k10_1_stmt⟩
end CaseProof10

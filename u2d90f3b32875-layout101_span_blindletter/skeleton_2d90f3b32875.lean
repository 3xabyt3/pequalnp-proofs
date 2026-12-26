
namespace W5A367G
open L99BL

def mt (a b : V) : Fin 3 × Fin 3 → ℚ := fun p => (a p.1 : ℚ) * (b p.2 : ℚ)

theorem Zs_left (S : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) (b : V) : Sat (fun a => mt a b ∈ S) where
  zero := by
    have : mt (fun _ => 0) b = 0 := funext fun p => by simp [mt]
    rw [this]; exact S.zero_mem
  comb := by
    intro s t a a' ha ha'
    have : mt (fun i => s * a i + t * a' i) b = (s : ℚ) • mt a b + (t : ℚ) • mt a' b :=
      funext fun p => by simp [mt]; ring
    rw [this]; exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ ha')
  sat := by
    intro k a hk ha
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have : mt a b = (k : ℚ)⁻¹ • mt (fun i => k * a i) b :=
      funext fun p => by simp [mt]; field_simp
    rw [this]; exact S.smul_mem _ ha

theorem Zs_right (S : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) (a : V) : Sat (fun b => mt a b ∈ S) where
  zero := by
    have : mt a (fun _ => 0) = 0 := funext fun p => by simp [mt]
    rw [this]; exact S.zero_mem
  comb := by
    intro s t b b' hb hb'
    have : mt a (fun i => s * b i + t * b' i) = (s : ℚ) • mt a b + (t : ℚ) • mt a b' :=
      funext fun p => by simp [mt]; ring
    rw [this]; exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ hb')
  sat := by
    intro k b hk hb
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have : mt a b = (k : ℚ)⁻¹ • mt a (fun i => k * b i) :=
      funext fun p => by simp [mt]; field_simp
    rw [this]; exact S.smul_mem _ hb

theorem run_eq (A : Lt → Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) (w : List Lt) :
    w.foldl (fun z e => (A e).mulVec z) x = run A x w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    simp only [List.foldl_cons, run] at *
    rw [ih]
    rfl

end W5A367G


theorem whole2d90 : let I:=Fin 3;
let V:=I → ℤ;
let M:=Matrix I I ℤ;
let L:=Option I × Bool;
let fit:=fun (A:L → M) (p s:I → Bool) =>
∃ u v:V,(∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
∀ c:I,((A (some c,true)).det = 0 ↔ s c = true) ∧
∃ (a b:V) (h:ℤ),∀ i j,
A (some c,false) i j = A (none,false) i j + a i * b j ∧
A (some c,true) i j = A (some c,false) i j +
(if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j);
let run:=fun (A:L → M) (x:V) (w:List L) => w.foldl (fun z e => (A e).mulVec z) x;
let test:=fun w:List L => (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
let ok:=fun (w:List L) (c:I) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c
let k:=fun i:I => ((some i,false):L); let d:L:=(some 1,true);
∀ (A B:L→M) (x y:V), let U:=run A x; let Y:=run B y; fit A ![true,true,false] ![true,false,false] → fit B ![false,false,true] ![false,true,true] →
((B (none,true)).mulVec y ≠ (B (none,false)).mulVec y ∧ x 0 = 0) → LinearIndependent ℤ ![y,Y [k 1],Y [k 2]] → ((∀ e ∈ [k 1,k 2,d], ∃ a b:ℤ, a≠0 ∧ b≠0 ∧ a • U [k 0,e] = b • U [k 0]) → ∀ e:L, (e.2=true ∨ e.1=some 2) → ∀ a b c m:ℤ,
a • U [d,k 2,e] + m • U [d,k 2] = b • U [d,k 1] + c • U [k 0] → b=0) → let E:=I × I → ℚ
let m:=fun (z t:V) (a:I × I) => (z a.1 : ℚ) * (t a.2 : ℚ)
let T:=fun w => m (U w) (Y w.reverse)
let G:=Submodule.span ℚ {z:E | ∃ w, test w ∧ (∀ c, ¬ok w c) ∧ T w = z}
let N:=fun c => Submodule.span ℚ {z:E | ∃ w, test w ∧ ¬ok w c ∧ T w = z}
let reads:=fun c (S:Submodule ℚ E) =>
(∃ p q:V, p ≠ 0 ∧ q ≠ 0 ∧ ∀ z, m p z ∈ S ∧ m z q ∈ S) ∧
(∀ w,test w → (ok w c ↔ T w ∉ S))
Module.finrank ℚ G < 5 → (∃ c, Module.finrank ℚ (N c) ≤ 7) →
(∀ c,Module.finrank ℚ G + 2 ≤ Module.finrank ℚ (N c) ∧ Module.finrank ℚ (N c) ≤ 8) →
(∀ c,∃ S:Submodule ℚ E, N c ≤ S ∧ Module.finrank ℚ S ≤ 8 ∧ reads c S) → (∀ Z ∈ [A (some 0,true),B d,B (some 2,true)], Z.adjugate ≠ 0) → (B (some 2,true)).adjugate * B d ≠ 0 → (∃ c:I, U [(some c,true)] = U [k c]) → (∀ c:I, U [(some c,true)] = U [k c] → Y [(some c,true)] ≠ Y [k c]) → False := by
  intro I V M L fit run test ok k d A B x y U Y hfA hfB hvis hli hH E m T G N reads hG hN7 hNc hS
    hadj hadj2 hbl hY
  obtain ⟨u, v, hAt, hAc⟩ := hfA
  obtain ⟨u', v', hBt, hBc⟩ := hfB
  have hdet : Matrix.det (A (some 0, true)) = 0 := ((hAc 0).1).2 rfl
  choose S hS using hS
  have hrun : ∀ (C : L → M) (z : V) (w : List L), run C z w = L99BL.run C z w :=
    fun C z w => W5A367G.run_eq C z w
  have hw : ∀ (w : List L99BL.Lt) (c : Fin 3), L99BL.test w →
      (¬ W5A367G.mt (L99BL.run A x w) (L99BL.run B y w.reverse) ∈ S c ↔ L99BL.ok w c) := by
    intro w c ht
    have h := (hS c).2.2.2 w ht
    have e1 : T w = W5A367G.mt (L99BL.run A x w) (L99BL.run B y w.reverse) := by
      show m (run A x w) (run B y w.reverse) = _
      rw [hrun, hrun]; rfl
    rw [e1] at h
    exact ⟨fun hn => h.2 hn, fun ho => h.1 ho⟩
  by_cases hblank : (A (none,true)).mulVec x = (A (none,false)).mulVec x
  · refine W5A367.IBL A B x y u' v' 0 (fun c a b => W5A367G.mt a b ∈ S c)
      (fun c b => W5A367G.Zs_left (S c) b) (fun c a => W5A367G.Zs_right (S c) a) hw hBt ?_ hdet
    have h1 := hrun A x [(none, true)]
    have h2 := hrun A x [(none, false)]
    rw [← h1, ← h2]
    exact hblank
  · obtain ⟨c, hc⟩ := hbl
    have hcL : L99BL.run A x [(some c, true)] = L99BL.run A x [(some c, false)] := by
      rw [← hrun, ← hrun]; exact hc
    have hvL : L99BL.run A x [(none, true)] ≠ L99BL.run A x [(none, false)] := by
      rw [← hrun, ← hrun]; exact hblank
    have hvx : L99BL.dot v x ≠ 0 := by
      intro h0; apply hvL
      funext i
      show L99BL.mul (A (none, true)) x i = L99BL.mul (A (none, false)) x i
      rw [L99BL.mul_r1 (A (none, false)) (A (none, true)) u v x hAt i, h0]; ring
    obtain ⟨-, a2, b2, h2, hh2⟩ := hAc 2
    have hA2 : ∀ i j, A (some 2, true) i j = A (some 2, false) i j + (u i + h2 * a2 i) * v j :=
      fun i j => by simpa using (hh2 i j).2
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> simp) with rfl | rfl | rfl
    · -- (b) c = 0: B(D0) = B(K0) + (u' + h a'0) v'^T; B1 with cs = 1
      obtain ⟨-, a', b', h', hh'⟩ := hBc 0
      have hB0 : ∀ i j, B (some 0, true) i j = B (some 0, false) i j + (u' i + h' * a' i) * v' j :=
        fun i j => by simpa using (hh' i j).2
      have hB1 := W5B1.B1 A B x y (fun i => u' i + h' * a' i) v' (L99BL.run A x [(some 0, false)])
        (fun i => u i + h2 * a2 i) v 0 1 (fun c a b => W5A367G.mt a b ∈ S c)
        (fun c b => W5A367G.Zs_left (S c) b) (fun c a => W5A367G.Zs_right (S c) a) hw hB0 hcL rfl
        (by decide) (by decide) (by decide) hA2
      sorry
    · -- (b) c = 1, cs = 0
      obtain ⟨-, a', b', h', hh'⟩ := hBc 1
      have hB0 : ∀ i j, B (some 1, true) i j = B (some 1, false) i j + (u' i + h' * a' i) * v' j :=
        fun i j => by simpa using (hh' i j).2
      have hB1 := W5B1.B1 A B x y (fun i => u' i + h' * a' i) v' (L99BL.run A x [(some 1, false)])
        (fun i => u i + h2 * a2 i) v 1 0 (fun c a b => W5A367G.mt a b ∈ S c)
        (fun c b => W5A367G.Zs_left (S c) b) (fun c a => W5A367G.Zs_right (S c) a) hw hB0 hcL rfl
        (by decide) (by decide) (by decide) hA2
      sorry
    · -- (a) c = 2: the blank is visible, so u + h2 a2 = 0 and A(D2) = A(K2) as matrices
      have hz : ∀ i, u i + h2 * a2 i = 0 := by
        intro i
        have e := congrFun hcL i
        change L99BL.mul (A (some 2, true)) x i = L99BL.mul (A (some 2, false)) x i at e
        rw [L99BL.mul_r1 (A (some 2, false)) (A (some 2, true)) _ v x hA2 i] at e
        have e' : L99BL.dot v x * (u i + h2 * a2 i) = 0 := by linarith
        exact (mul_eq_zero.mp e').resolve_left hvx
      have hAeq : A (some 2, true) = A (some 2, false) := by
        funext i j; rw [hA2 i j, hz i]; ring
      obtain ⟨-, a', b', h', hh'⟩ := hBc 2
      have hB2 : ∀ i j, B (some 2, true) i j = B (some 2, false) i j + u' i * (v' j + h' * b' j) :=
        fun i j => by simpa using (hh' i j).2
      have hA1 := W5A1.A1 A B x y u' (fun j => v' j + h' * b' j) (L99BL.run A x [(some 2, false)])
        (fun c a b => W5A367G.mt a b ∈ S c) (fun c a => W5A367G.Zs_right (S c) a) hw hB2 hcL rfl hAeq
      have hdetY : L99BL.det3 y (L99BL.mul (B (some 1, false)) y) (L99BL.mul (B (some 2, false)) y) ≠ 0 := by
        apply W5LI.det3_ne_of_li
        have e1 : Y [k 1] = L99BL.mul (B (some 1, false)) y := by
          show run B y [k 1].reverse = _
          rw [hrun]; rfl
        have e2 : Y [k 2] = L99BL.mul (B (some 2, false)) y := by
          show run B y [k 2].reverse = _
          rw [hrun]; rfl
        rw [← e1, ← e2]; exact hli
      -- φ = ν'^T B(K2)
      let φ : L99BL.V := fun j => (v' 0 + h' * b' 0) * B (some 2, false) 0 j
        + (v' 1 + h' * b' 1) * B (some 2, false) 1 j + (v' 2 + h' * b' 2) * B (some 2, false) 2 j
      have hφ : ∀ z, L99BL.dot (fun j => v' j + h' * b' j) (L99BL.mul (B (some 2, false)) z)
          = L99BL.dot φ z := by
        intro z; simp only [L99BL.dot, L99BL.mul, φ, Fin.sum_univ_three]; ring
      obtain ⟨g1, g2, g3⟩ := hA1
      rw [show L99BL.run B y [(some 2, false)] = L99BL.mul (B (some 2, false)) y from rfl, hφ] at g1
      rw [show L99BL.run B y [(some 1, false), (some 2, false)]
          = L99BL.mul (B (some 2, false)) (L99BL.mul (B (some 1, false)) y) from rfl, hφ] at g2
      rw [show L99BL.run B y [(some 2, false), (some 2, false)]
          = L99BL.mul (B (some 2, false)) (L99BL.mul (B (some 2, false)) y) from rfl, hφ] at g3
      have hφ0 : ∀ j, φ j = 0 :=
        W5A1.kill3 ![y, L99BL.mul (B (some 1, false)) y, L99BL.mul (B (some 2, false)) y] φ hdetY g1 g2 g3
      sorry

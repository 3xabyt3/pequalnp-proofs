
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

theorem childBlank : let I:=Fin 3;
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
((B (none,true)).mulVec y ≠ (B (none,false)).mulVec y ∧ ¬(x 0 = 0)) → LinearIndependent ℤ ![y,Y [k 1],Y [k 2]] → ((∀ e ∈ [k 1,k 2,d], ∃ a b:ℤ, a≠0 ∧ b≠0 ∧ a • U [k 0,e] = b • U [k 0]) → ∀ e:L, (e.2=true ∨ e.1=some 2) → ∀ a b c m:ℤ,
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
(∀ c,∃ S:Submodule ℚ E, N c ≤ S ∧ Module.finrank ℚ S ≤ 8 ∧ reads c S) → (∀ Z ∈ [A (some 0,true),B d,B (some 2,true)], Z.adjugate ≠ 0) → (B (some 2,true)).adjugate * B d ≠ 0 → (∃ c:I, U [(some c,true)] = U [k c]) → (∀ c:I, U [(some c,true)] = U [k c] → Y [(some c,true)] ≠ Y [k c]) → (A (none,true)).mulVec x = (A (none,false)).mulVec x → False := by
  intro I V M L fit run test ok k d A B x y U Y hfA hfB hvis hli hH E m T G N reads hG hN7 hNc hS
    hadj hadj2 hbl hY hblank
  obtain ⟨u, v, hAt, hAc⟩ := hfA
  obtain ⟨u', v', hBt, -⟩ := hfB
  have hdet : Matrix.det (A (some 0, true)) = 0 := ((hAc 0).1).2 rfl
  choose S hS using hS
  have hrun : ∀ (C : L → M) (z : V) (w : List L), run C z w = L99BL.run C z w :=
    fun C z w => W5A367G.run_eq C z w
  refine W5A367.IBL A B x y u' v' 0 (fun c a b => W5A367G.mt a b ∈ S c)
    (fun c b => W5A367G.Zs_left (S c) b) (fun c a => W5A367G.Zs_right (S c) a) ?_ hBt ?_ hdet
  · intro w c ht
    have h := (hS c).2.2.2 w ht
    have e1 : T w = W5A367G.mt (L99BL.run A x w) (L99BL.run B y w.reverse) := by
      show m (run A x w) (run B y w.reverse) = _
      rw [hrun, hrun]; rfl
    rw [e1] at h
    exact ⟨fun hn => h.2 hn, fun ho => h.1 ho⟩
  · have h1 := hrun A x [(none, true)]
    have h2 := hrun A x [(none, false)]
    rw [← h1, ← h2]
    exact hblank

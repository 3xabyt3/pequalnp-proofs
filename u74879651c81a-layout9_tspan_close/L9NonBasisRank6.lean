import Mathlib

namespace W2L9C

/-- tensor of two integer vectors as a rational function on `Fin 3 × Fin 3` (the screen's `v w`). -/
def tens (a b : Fin 3 → ℤ) : Fin 3 × Fin 3 → ℚ := fun p => ((a p.1 * b p.2 : ℤ) : ℚ)

/-- LEMMA L2 (colour 1 / 2 of opposite layout 9): the bad span holds `X0⊗Y0`, `n⊗Y0`, `X2⊗Y2`;
`X1 ∥ X2`, `g0 Y0 + g1 Y1 + g2 Y2 = 0` with `g1 ≠ 0`, and `k X1 = s X0 + t n` (`k ≠ 0`) give `X1⊗Y1` in it. -/
theorem close_c1 (S : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) {X0 X1 X2 n Y0 Y1 Y2 : Fin 3 → ℤ}
    (hX0 : tens X0 Y0 ∈ S) (hn : tens n Y0 ∈ S) (hX2 : tens X2 Y2 ∈ S)
    {a b : ℤ} (ha : a ≠ 0) (hab : ∀ i, a * X1 i = b * X2 i)
    {g0 g1 g2 : ℤ} (hg1 : g1 ≠ 0) (hg : ∀ i, g0 * Y0 i + g1 * Y1 i + g2 * Y2 i = 0)
    {k s t : ℤ} (hk : k ≠ 0) (hst : ∀ i, k * X1 i = s * X0 i + t * n i) :
    tens X1 Y1 ∈ S := by
  have key : tens X1 Y1 = ((-(g0 : ℚ) * s) / (g1 * k)) • tens X0 Y0 + ((-(g0 : ℚ) * t) / (g1 * k)) • tens n Y0
      + ((-(g2 : ℚ) * b) / (g1 * a)) • tens X2 Y2 := by
    funext p
    obtain ⟨i, j⟩ := p
    simp only [tens, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    have h1 := hab i; have h2 := hg j; have h3 := hst i
    have qa : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have qg : (g1 : ℚ) ≠ 0 := by exact_mod_cast hg1
    have qk : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have e1 : (a : ℚ) * X1 i = b * X2 i := by exact_mod_cast h1
    have e2 : (g0 : ℚ) * Y0 j + g1 * Y1 j + g2 * Y2 j = 0 := by exact_mod_cast h2
    have e3 : (k : ℚ) * X1 i = s * X0 i + t * n i := by exact_mod_cast h3
    field_simp
    linear_combination (-(g0:ℚ) * a * Y0 j) * e3 + (-(g2:ℚ) * k * Y2 j) * e1 + ((a:ℚ) * k * X1 i) * e2
  rw [key]
  exact S.add_mem (S.add_mem (S.smul_mem _ hX0) (S.smul_mem _ hn)) (S.smul_mem _ hX2)

/-- LEMMA L3 (colour 0): the bad span holds `X1⊗Y1`, `X2⊗Y2`, `n⊗Y0`; `X1 ∥ X2` (`a X1 = b X2`, `b ≠ 0`),
`g0 Y0 + g1 Y1 + g2 Y2 = 0` with `g0 ≠ 0`, and `k X0 = s X1 + t n` (`k ≠ 0`) give `X0⊗Y0` in it. -/
theorem close_c0 (S : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) {X0 X1 X2 n Y0 Y1 Y2 : Fin 3 → ℤ}
    (hX1 : tens X1 Y1 ∈ S) (hX2 : tens X2 Y2 ∈ S) (hn : tens n Y0 ∈ S)
    {a b : ℤ} (ha : a ≠ 0) (hab : ∀ i, a * X1 i = b * X2 i)
    {g0 g1 g2 : ℤ} (hg0 : g0 ≠ 0) (hg : ∀ i, g0 * Y0 i + g1 * Y1 i + g2 * Y2 i = 0)
    {k s t : ℤ} (hk : k ≠ 0) (hst : ∀ i, k * X0 i = s * X1 i + t * n i) :
    tens X0 Y0 ∈ S := by
  -- X1⊗Y0 = -(1/g0)(g1 X1⊗Y1 + g2 X1⊗Y2), X1⊗Y2 = (b/a)... use X2 = (a/b) X1 instead
  have key : tens X0 Y0 = ((-(s : ℚ) * g1) / (k * g0)) • tens X1 Y1
      + ((-(s : ℚ) * g2 * b) / (k * g0 * a)) • tens X2 Y2 + ((t : ℚ) / k) • tens n Y0 := by
    funext p
    obtain ⟨i, j⟩ := p
    simp only [tens, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    have h1 := hab i; have h2 := hg j; have h3 := hst i
    have qa : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have qg : (g0 : ℚ) ≠ 0 := by exact_mod_cast hg0
    have qk : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have e1 : (a : ℚ) * X1 i = b * X2 i := by exact_mod_cast h1
    have e2 : (g0 : ℚ) * Y0 j + g1 * Y1 j + g2 * Y2 j = 0 := by exact_mod_cast h2
    have e3 : (k : ℚ) * X0 i = s * X1 i + t * n i := by exact_mod_cast h3
    field_simp
    linear_combination (g0 * a * Y0 j) * e3 + (-(s:ℚ) * g2 * Y2 j) * e1 + ((s:ℚ) * a * X1 i) * e2
  rw [key]
  exact S.add_mem (S.add_mem (S.smul_mem _ hX1) (S.smul_mem _ hX2)) (S.smul_mem _ hn)



theorem dep_nonzero {P Q R : Fin 3 → ℤ} {g0 g1 g2 : ℤ} (h : ∀ j, g0 * P j + g1 * Q j + g2 * R j = 0)
    (hne : g0 ≠ 0 ∨ g1 ≠ 0 ∨ g2 ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (hQR : ¬ ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ i, a * Q i = b * R i) : g0 ≠ 0 := by
  intro h0
  by_cases h1 : g1 = 0
  · have h2 : g2 ≠ 0 := by rcases hne with h | h | h <;> simp_all
    apply hR; funext j; have := h j; rw [h0, h1] at this
    simpa [h2] using this
  by_cases h2 : g2 = 0
  · apply hQ; funext j; have := h j; rw [h0, h2] at this
    simpa [h1] using this
  exact hQR ⟨g1, -g2, h1, neg_ne_zero.mpr h2, fun i => by have := h i; rw [h0] at this; linarith⟩

def crs (a b : Fin 3 → ℤ) : Fin 3 → ℤ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
def dot (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem plane_id (a b w : Fin 3 → ℤ) (hdet : (a 1 * b 2 - a 2 * b 1) * w 0 + (a 2 * b 0 - a 0 * b 2) * w 1
    + (a 0 * b 1 - a 1 * b 0) * w 2 = 0) : ∀ i, dot (crs a b) (crs a b) * w i
    = dot w (crs b (crs a b)) * a i + dot w (crs (crs a b) a) * b i := by
  intro i; fin_cases i
  · simp [dot, crs]; linear_combination (a 1 * b 2 - a 2 * b 1) * hdet
  · simp [dot, crs]; linear_combination (a 2 * b 0 - a 0 * b 2) * hdet
  · simp [dot, crs]; linear_combination (a 0 * b 1 - a 1 * b 0) * hdet

theorem dot_self_ne {c : Fin 3 → ℤ} (hc : c ≠ 0) : dot c c ≠ 0 := by
  intro h; apply hc; unfold dot at h
  have h0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  have h2 : c 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  funext i; fin_cases i <;> simp [h0, h1, h2]

theorem nonbasis : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let k:=fun i:I=>((some i,false):L);let f:L:=(none,false);let d:L:=(none,true);
∀ (A B:L→M)(x y:V),fit A ![2,1,1] ![2,1,1] → fit B ![0,1,1] ![0,1,1] →
let U:=run A x;let R:=run B y;let par:=fun (u v:V)=>∃ a b:ℤ,a≠0 ∧ b≠0 ∧ ∀ i,a*u i=b*v i;let X:=fun i:I=>U [k i];let Y:=fun i:I=>R [k i];
(¬par (X 0) (X 1) ∧ ¬par (X 0) (X 2) ∧ par (X 1) (X 2)) → (¬LinearIndependent ℤ Y ∧ ¬par (Y 0) (Y 1) ∧ ¬par (Y 0) (Y 2) ∧ ¬par (Y 1) (Y 2)) → U [f]≠0 →
(let J := fun (X : List L → V) => ∀ a b : ℤ, a • X [d] = b • X [f] → a = 0 ∨ LinearIndependent ℤ (fun i : I => X [d,k i]);
J U ∧ J R) → let W:=fun w:List L=>R w.reverse;let test:=fun w:List L => (w.filter fun e => e.1.isNone).length≤1 ∧ (w.length≤2 ∨ (w.length=3 ∧ ∀ e∈w,e.1≠none));
let ok:=fun (c:I) (w:List L) => ∀ e∈w,e.2=true ∨ e.1=some c;
let v:=fun (w:List L) (p:I×I) => ((U w p.1 * W w p.2 : ℤ) : ℚ);
let hull:=fun (f:List L→Prop) => Submodule.span ℚ {z:I×I→ℚ | ∃ w,test w ∧ f w ∧ v w=z};
(X 0 0 * (X 1 1 * U [f] 2 - X 1 2 * U [f] 1) - X 0 1 * (X 1 0 * U [f] 2 - X 1 2 * U [f] 0) + X 0 2 * (X 1 0 * U [f] 1 - X 1 1 * U [f] 0) = 0) → ∃ c w,test w ∧ ok c w ∧ v w ∈ hull (fun u => ¬ok c u) := by
  intro I V M L fit run k f d A B x y hfA hB U R par X Y hX hY hUf hJ W test ok v hull hdet
  obtain ⟨u', v', -, hcB⟩ := hB
  obtain ⟨a0, b0, h0, hK0⟩ := hcB 0
  have hBK0 : ∀ i j, B (some 0, false) i j = B (none, false) i j := fun i j => by
    have := (hK0 i j).1; simpa using this
  have mem : ∀ (c : I) (w : List L), test w → ¬ ok c w → v w ∈ hull (fun u => ¬ ok c u) :=
    fun c w ht hn => Submodule.subset_span ⟨w, ht, hn, rfl⟩
  have vt : ∀ w, v w = tens (U w) (W w) := fun w => rfl
  have WK : ∀ i, W [k i] = Y i := fun i => rfl
  have Wf : W [f] = Y 0 := by
    funext i; show (∑ j, B (none,false) i j * y j) = ∑ j, B (some 0,false) i j * y j
    simp only [hBK0]
  -- trivial case: some Y c = 0 makes v [k c] = 0
  have tk : ∀ c : I, test [k c] := fun c => ⟨by simp [k], Or.inl (by simp)⟩
  have okk : ∀ c : I, ok c [k c] := fun c e he => by simp at he; subst he; right; rfl
  have nok : ∀ c c' : I, c ≠ c' → ¬ ok c [k c'] := fun c c' hcc h => by
    rcases h (k c') (by simp) with h | h
    · simp [k] at h
    · simp [k] at h; exact hcc h.symm
  have nokf : ∀ c : I, ¬ ok c [f] := fun c h => by
    rcases h f (by simp) with h | h <;> simp [f] at h
  have tf : test [f] := ⟨by simp [f], Or.inl (by simp)⟩
  by_cases hY0 : Y 0 = 0
  · refine ⟨0, [k 0], tk 0, okk 0, ?_⟩
    have : v [k 0] = 0 := by funext p; simp [vt, tens, WK, hY0]
    rw [this]; exact Submodule.zero_mem _
  by_cases hY1 : Y 1 = 0
  · refine ⟨1, [k 1], tk 1, okk 1, ?_⟩
    have : v [k 1] = 0 := by funext p; simp [vt, tens, WK, hY1]
    rw [this]; exact Submodule.zero_mem _
  by_cases hY2 : Y 2 = 0
  · refine ⟨2, [k 2], tk 2, okk 2, ?_⟩
    have : v [k 2] = 0 := by funext p; simp [vt, tens, WK, hY2]
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨hX01, hX02, ⟨pa, pb, hpa, hpb, hpab⟩⟩ := hX
  obtain ⟨hYdep, hY01, hY02, hY12⟩ := hY
  rw [Fintype.not_linearIndependent_iff] at hYdep
  obtain ⟨g, hg, i0, hi0⟩ := hYdep
  have hgj : ∀ j, g 0 * Y 0 j + g 1 * Y 1 j + g 2 * Y 2 j = 0 := fun j => by
    have := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have h3 : (∑ x : Fin 3, g x * Y x j) = 0 := this
    simpa [Fin.sum_univ_three] using h3
  have hne : g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
    fin_cases i0 <;> simp_all
  have g0ne : g 0 ≠ 0 := dep_nonzero hgj hne hY1 hY2 hY12
  have g1ne : g 1 ≠ 0 := dep_nonzero (P := Y 1) (Q := Y 0) (R := Y 2) (g1 := g 0)
    (fun j => by have := hgj j; linarith) (by tauto) hY0 hY2 hY02
  have nf : U [f] ≠ 0 := hUf
  set n := U [f] with hn
  have vf : v [f] = tens n (Y 0) := by rw [vt, Wf]
  have v0 : v [k 0] = tens (X 0) (Y 0) := by rw [vt, WK]
  have v1 : v [k 1] = tens (X 1) (Y 1) := by rw [vt, WK]
  have v2 : v [k 2] = tens (X 2) (Y 2) := by rw [vt, WK]
  by_cases hc : crs (X 0) n = 0
  · -- X0 parallel to n: X0 in span(X1, n), close colour 0
    obtain ⟨m, hm⟩ : ∃ m, n m ≠ 0 := by
      by_contra h; push Not at h; exact nf (funext h)
    have hc' : ∀ i j, X 0 i * n j = X 0 j * n i := by
      have e0 := congrFun hc 0; have e1 := congrFun hc 1; have e2 := congrFun hc 2
      simp [crs] at e0 e1 e2
      intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    refine ⟨0, [k 0], tk 0, okk 0, ?_⟩
    rw [v0]
    exact close_c0 _ (by rw [← v1]; exact mem 0 _ (tk 1) (nok 0 1 (by decide)))
      (by rw [← v2]; exact mem 0 _ (tk 2) (nok 0 2 (by decide)))
      (by rw [← vf]; exact mem 0 _ tf (nokf 0)) hpa hpab g0ne hgj hm
      (s := 0) (t := X 0 m) (fun i => by have := hc' i m; linarith)
  · -- X0, n independent: X1 in span(X0, n), close colour 1
    have hdet' : (X 0 1 * n 2 - X 0 2 * n 1) * X 1 0 + (X 0 2 * n 0 - X 0 0 * n 2) * X 1 1
        + (X 0 0 * n 1 - X 0 1 * n 0) * X 1 2 = 0 := by linarith [hdet]
    have pid := plane_id (X 0) n (X 1) hdet'
    refine ⟨1, [k 1], tk 1, okk 1, ?_⟩
    rw [v1]
    exact close_c1 _ (by rw [← v0]; exact mem 1 _ (tk 0) (nok 1 0 (by decide)))
      (by rw [← vf]; exact mem 1 _ tf (nokf 1))
      (by rw [← v2]; exact mem 1 _ (tk 2) (nok 1 2 (by decide))) hpa hpab g1ne
      (g0 := g 0) (g2 := g 2) (fun j => hgj j) (dot_self_ne hc) pid

theorem piece_det0 : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let k:=fun i:I=>((some i,false):L);let f:L:=(none,false);let d:L:=(none,true);
(¬ (∀ n : ℕ, n = n + 1)) → ∀ (A B:L→M)(x y:V),fit A ![2,1,1] ![2,1,1] → fit B ![0,1,1] ![0,1,1] →
let U:=run A x;let R:=run B y;let par:=fun (u v:V)=>∃ a b:ℤ,a≠0 ∧ b≠0 ∧ ∀ i,a*u i=b*v i;let X:=fun i:I=>U [k i];let Y:=fun i:I=>R [k i];
(¬par (X 0) (X 1) ∧ ¬par (X 0) (X 2) ∧ par (X 1) (X 2)) → (¬LinearIndependent ℤ Y ∧ ¬par (Y 0) (Y 1) ∧ ¬par (Y 0) (Y 2) ∧ ¬par (Y 1) (Y 2)) → U [f]≠0 →
(let J := fun (X : List L → V) => ∀ a b : ℤ, a • X [d] = b • X [f] → a = 0 ∨ LinearIndependent ℤ (fun i : I => X [d,k i]);
J U ∧ J R) → let W:=fun w:List L=>R w.reverse;let test:=fun w:List L => (w.filter fun e => e.1.isNone).length≤1 ∧ (w.length≤2 ∨ (w.length=3 ∧ ∀ e∈w,e.1≠none));
let ok:=fun (c:I) (w:List L) => ∀ e∈w,e.2=true ∨ e.1=some c;
let v:=fun (w:List L) (p:I×I) => ((U w p.1 * W w p.2 : ℤ) : ℚ);
let hull:=fun (f:List L→Prop) => Submodule.span ℚ {z:I×I→ℚ | ∃ w,test w ∧ f w ∧ v w=z};
let Z:=hull (fun w => ∀ c,¬ok c w);Module.finrank ℚ Z=6 → (X 0 0 * (X 1 1 * U [f] 2 - X 1 2 * U [f] 1) - X 0 1 * (X 1 0 * U [f] 2 - X 1 2 * U [f] 0) + X 0 2 * (X 1 0 * U [f] 1 - X 1 1 * U [f] 0) = 0) → ¬(∀ c w,test w → (v w ∉ (Z ⊔ Submodule.span ℚ {z:I×I→ℚ | ∃ i:I,i≠c ∧ v [(some i,false)]=z}) ↔ ok c w)) := by
  intro I V M L fit run k f d _ A B x y hfA hB U R par X Y hX hY hUf hJ W test ok v hull Z _ hdet hall
  obtain ⟨c, w, ht, hok, hmem⟩ := nonbasis A B x y hfA hB hX hY hUf hJ hdet
  have hle : hull (fun u => ¬ ok c u) ≤ Z ⊔ Submodule.span ℚ {z:I×I→ℚ | ∃ i:I,i≠c ∧ v [(some i,false)]=z} := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨u, hu, hn, rfl⟩
    by_contra hz
    exact hn ((hall c u hu).mp hz)
  exact (hall c w ht).mpr hok (hle hmem)

end W2L9C

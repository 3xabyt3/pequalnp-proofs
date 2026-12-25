import Mathlib

/-!
# Layout 99, blind blank (LEMMA BL)

Opposite readers of width 3 (left `run A x w`, right `run B y w.reverse`), one score per colour given as
membership of a tensor in a span (`cut` form).  If the left reader cannot see the blank toggle at `x`
(`run A x [(none,true)] = run A x [(none,false)]`) the word conditions through length 3 are contradictory
(`L99BL.BL`); the mirror with the right reader blind is `L99BL.BL_right`.  `piece_left` / `piece_right`
instantiate the two lemmas on the `fit` / `cut` shapes of the layout-99 pieces.  Mathlib only, no division:
span facts are kept as membership (`Sat`), linear algebra over `ℤ³` goes through `det3` and Cramer.
-/

namespace L99BL

abbrev V := Fin 3 → ℤ
abbrev Mx := Fin 3 → Fin 3 → ℤ
abbrev Lt := Option (Fin 3) × Bool

def run (A : Lt → Mx) (x : V) (w : List Lt) : V := w.foldl (fun t e i => ∑ j, A e i j * t j) x
def mul (M : Mx) (t : V) : V := fun i => ∑ j, M i j * t j
def dot (a b : V) : ℤ := ∑ i, a i * b i
def det3 (a b c : V) : ℤ :=
  (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2
def crs (a b : V) : V := fun i => a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1)
def psi (e : Fin 3 → V) (k : Fin 3) : V := crs (e (k + 1)) (e (k + 2))
def Par (a b : V) : Prop := ∀ i j, a i * b j = a j * b i
def test (w : List Lt) : Prop := (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
def ok (w : List Lt) (c : Fin 3) : Prop := ∀ e ∈ w, e.2 = true ∨ e.1 = some c

/-- A predicate on `ℤ³` that behaves like (the integer points of) a rational subspace. -/
structure Sat (P : V → Prop) : Prop where
  zero : P (fun _ => 0)
  comb : ∀ (s t : ℤ) (a b : V), P a → P b → P (fun i => s * a i + t * b i)
  sat : ∀ (k : ℤ) (a : V), k ≠ 0 → P (fun i => k * a i) → P a

/-! ### small tools -/

theorem vec3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i
  exacts [h0, h1, h2]

theorem fin3_cover : ∀ c0 c1 c2 : Fin 3, c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
    ∀ k : Fin 3, k = c0 ∨ k = c1 ∨ k = c2 := by decide

theorem crs0 (a b : V) : crs a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
theorem crs1 (a b : V) : crs a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
theorem crs2 (a b : V) : crs a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem dot_crs (a b w : V) : dot (crs a b) w = det3 a b w := by
  simp only [dot, Fin.sum_univ_three, crs0, crs1, crs2, det3]

theorem psi_dot0 (e : Fin 3 → V) (w : V) : dot (psi e 0) w = det3 (e 1) (e 2) w := dot_crs (e 1) (e 2) w
theorem psi_dot1 (e : Fin 3 → V) (w : V) : dot (psi e 1) w = det3 (e 2) (e 0) w := dot_crs (e 2) (e 0) w
theorem psi_dot2 (e : Fin 3 → V) (w : V) : dot (psi e 2) w = det3 (e 0) (e 1) w := dot_crs (e 0) (e 1) w

theorem psi_diag (e : Fin 3 → V) : ∀ k, dot (psi e k) (e k) = det3 (e 0) (e 1) (e 2) := by
  refine vec3 ?_ ?_ ?_
  · rw [psi_dot0]; simp only [det3]; ring
  · rw [psi_dot1]; simp only [det3]; ring
  · rw [psi_dot2]

theorem cramer (a b c l f : V) :
    det3 a b c * dot f l = det3 l b c * dot f a + det3 a l c * dot f b + det3 a b l * dot f c := by
  simp only [det3, dot, Fin.sum_univ_three]; ring

/-- vector Cramer: coordinates of `g` in the basis `e` are the pairings with `psi e`. -/
theorem cramer_vec (e : Fin 3 → V) (g : V) : ∀ i, det3 (e 0) (e 1) (e 2) * g i
    = dot (psi e 0) g * e 0 i + dot (psi e 1) g * e 1 i + dot (psi e 2) g * e 2 i := by
  rw [psi_dot0, psi_dot1, psi_dot2]
  refine vec3 ?_ ?_ ?_ <;> (simp only [det3]; ring)

theorem plane_id (a b w : V) : ∀ i, dot (crs a b) (crs a b) * w i
    = dot w (crs b (crs a b)) * a i + dot w (crs (crs a b) a) * b i + det3 a b w * crs a b i := by
  refine vec3 ?_ ?_ ?_ <;> (simp only [dot, Fin.sum_univ_three, crs0, crs1, crs2, det3]; ring)

theorem mul_r1 (M M' : Mx) (r v w : V) (h : ∀ i j, M' i j = M i j + r i * v j) (i : Fin 3) :
    mul M' w i = mul M w i + dot v w * r i := by
  simp only [mul, dot, Fin.sum_univ_three, h]; ring

theorem dot_r1 (M M' : Mx) (r v w : V) (h : ∀ i j, M' i j = M i j + r i * v j) (f : V) :
    dot f (mul M' w) = dot f (mul M w) + dot v w * dot f r := by
  simp only [mul, dot, Fin.sum_univ_three, h]; ring

theorem mul_scale (M : Mx) (α β : ℤ) (a a' : V) (h : ∀ t, α * a t = β * a' t) (t : Fin 3) :
    α * mul M a t = β * mul M a' t := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [mul, Fin.sum_univ_three]
  linear_combination M t 0 * h0 + M t 1 * h1 + M t 2 * h2

/-! ### saturated predicates -/

theorem Sat.of_eq {P : V → Prop} (h : Sat P) {a b : V} (w : V) (k s t : ℤ) (hk : k ≠ 0) (ha : P a)
    (hb : P b) (e : ∀ i, k * w i = s * a i + t * b i) : P w := by
  apply h.sat k w hk
  have : (fun i => k * w i) = fun i => s * a i + t * b i := funext e
  rw [this]; exact h.comb s t a b ha hb

theorem Sat.scale_iff {P : V → Prop} (h : Sat P) (α β : ℤ) (hα : α ≠ 0) (hβ : β ≠ 0) (a a' : V)
    (e : ∀ i, α * a i = β * a' i) : P a ↔ P a' :=
  ⟨fun ha => h.of_eq a' β α 0 hβ ha ha (fun i => by have := e i; linarith),
   fun ha => h.of_eq a α β 0 hα ha ha (fun i => by have := e i; linarith)⟩

/-- division-free Cramer: `a, b, w ∈ P`, `ξ ∉ P` gives `det3 a b w = 0`. -/
theorem sat_cramer {P : V → Prop} (h : Sat P) {a b w ξ : V} (ha : P a) (hb : P b) (hw : P w)
    (hξ : ¬ P ξ) : det3 a b w = 0 := by
  by_contra hd
  apply hξ
  have hq : P (fun i => det3 ξ b w * a i + det3 a ξ w * b i) := h.comb _ _ a b ha hb
  refine h.of_eq ξ (det3 a b w) 1 (det3 a b ξ) hd hq hw ?_
  refine vec3 ?_ ?_ ?_ <;> (simp only [det3]; ring)

theorem sat_nonpar {Q Q' : V → Prop} (hQ : Sat Q) (hQ' : Sat Q') {a b : V} (ha : Q a) (hb : ¬ Q b)
    (ha' : ¬ Q' a) : ¬ Par a b := by
  intro hp
  by_cases h0 : ∀ i, a i = 0
  · apply ha'
    have : a = fun _ => 0 := funext h0
    rw [this]; exact hQ'.zero
  · obtain ⟨i, hi⟩ := not_forall.mp h0
    exact hb (hQ.of_eq b (a i) (b i) 0 hi ha ha (fun j => by have := hp i j; linarith))

theorem sat_plane {P : V → Prop} (h : Sat P) {a b w : V} (ha : P a) (hb : P b) (hab : ¬ Par a b)
    (hd : det3 a b w = 0) : P w := by
  have hN : dot (crs a b) (crs a b) ≠ 0 := by
    intro hN
    apply hab
    simp only [dot, Fin.sum_univ_three, crs0, crs1, crs2] at hN
    have s0 := mul_self_nonneg (a 1 * b 2 - a 2 * b 1)
    have s1 := mul_self_nonneg (a 2 * b 0 - a 0 * b 2)
    have s2 := mul_self_nonneg (a 0 * b 1 - a 1 * b 0)
    have z0 : (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) = 0 := by linarith
    have z1 : (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) = 0 := by linarith
    have z2 : (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) = 0 := by linarith
    have y0 := mul_self_eq_zero.mp z0
    have y1 := mul_self_eq_zero.mp z1
    have y2 := mul_self_eq_zero.mp z2
    refine vec3 (vec3 ?_ ?_ ?_) (vec3 ?_ ?_ ?_) (vec3 ?_ ?_ ?_) <;> linarith
  refine h.of_eq w _ (dot w (crs b (crs a b))) (dot w (crs (crs a b) a)) hN ha hb (fun i => ?_)
  have := plane_id a b w i
  rw [hd, zero_mul, add_zero] at this
  exact this

theorem sat_iff {P : V → Prop} (h : Sat P) {a b ξ : V} (ha : P a) (hb : P b) (hξ : ¬ P ξ)
    (hab : ¬ Par a b) (w : V) : P w ↔ det3 a b w = 0 :=
  ⟨fun hw => sat_cramer h ha hb hw hξ, sat_plane h ha hb hab⟩

/-! ### scalar steps -/

/-- a functional whose `D`-pullback is proportional to itself on the basis `e` is so everywhere. -/
theorem lefteig (e : Fin 3 → V) (ψ : V) (D : Mx) (E Δ : ℤ) (hE : det3 (e 0) (e 1) (e 2) ≠ 0)
    (h : ∀ j, E * dot ψ (mul D (e j)) = Δ * dot ψ (e j)) (w : V) :
    E * dot ψ (mul D w) = Δ * dot ψ w := by
  obtain ⟨f, hf⟩ : ∃ f : V, ∀ a, dot f a = E * dot ψ (mul D a) - Δ * dot ψ a :=
    ⟨fun j => E * (ψ 0 * D 0 j + ψ 1 * D 1 j + ψ 2 * D 2 j) - Δ * ψ j, fun a => by
      simp only [dot, mul, Fin.sum_univ_three]; ring⟩
  have hc := cramer (e 0) (e 1) (e 2) w f
  have h0 : dot f (e 0) = 0 := by rw [hf, h 0]; ring
  have h1 : dot f (e 1) = 0 := by rw [hf, h 1]; ring
  have h2 : dot f (e 2) = 0 := by rw [hf, h 2]; ring
  rw [h0, h1, h2] at hc
  have h3 : det3 (e 0) (e 1) (e 2) * dot f w = 0 := by rw [hc]; ring
  have h4 := (mul_eq_zero.mp h3).resolve_left hE
  rw [hf] at h4
  linarith

/-- step 3 of the lemma in scalars: two parallel vectors with coordinates `p`, `q`. -/
theorem ratio (E : ℤ) {pk pk' qk qk' tk tk' xk xk' djk djk' dik dik' : ℤ} (hpq : pk * qk' = pk' * qk)
    (h1 : E * pk = djk * xk) (h1' : E * pk' = djk' * xk') (h2 : E * qk = djk * tk)
    (h2' : E * qk' = djk' * tk') (h3 : E * tk = dik * xk) (h3' : E * tk' = dik' * xk')
    (n1 : djk ≠ 0) (n1' : djk' ≠ 0) (n2 : xk ≠ 0) (n2' : xk' ≠ 0) : dik' = dik := by
  have key : djk * xk * djk' * xk' * (dik' - dik) = 0 := by
    linear_combination (-(djk' * xk' * dik')) * h1 - (E * pk * djk') * h3' - (E ^ 2 * pk) * h2'
      + (djk * xk * dik) * h1' + (E * pk' * djk) * h3 + (E ^ 2 * pk') * h2 + E ^ 3 * hpq
  have hX : djk * xk * djk' * xk' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n1') n2'
  have := (mul_eq_zero.mp key).resolve_left hX
  linarith

/-! ### words -/

theorem tt0 : test [(none, true)] := by simp [test]
theorem tt1 (o : Fin 3) (b : Bool) : test [(none, true), (some o, b)] := by simp [test]
theorem tt2 (o1 : Fin 3) (b1 : Bool) (o2 : Fin 3) (b2 : Bool) :
    test [(none, true), (some o1, b1), (some o2, b2)] := by simp [test]
theorem t1 (o : Fin 3) (b : Bool) : test [(some o, b)] := by simp [test]
theorem t2 (o1 : Fin 3) (b1 : Bool) (o2 : Fin 3) (b2 : Bool) : test [(some o1, b1), (some o2, b2)] := by
  simp [test]
theorem ok0 (c : Fin 3) : ok [] c := by simp [ok]
theorem okK (j c : Fin 3) : ok [(some j, false)] c ↔ j = c := by simp [ok]
theorem okD (j c : Fin 3) : ok [(some j, true)] c := by simp [ok]
theorem okKD (j i c : Fin 3) : ok [(some j, false), (some i, true)] c ↔ j = c := by simp [ok]
theorem okDK (i j c : Fin 3) : ok [(some i, true), (some j, false)] c ↔ j = c := by simp [ok]
theorem okKK (i j c : Fin 3) : ok [(some i, false), (some j, false)] c ↔ i = c ∧ j = c := by simp [ok]
theorem test_rev (w : List Lt) : test w.reverse ↔ test w := by simp [test, List.filter_reverse]
theorem ok_rev (w : List Lt) (c : Fin 3) : ok w.reverse c ↔ ok w c := by simp [ok]

/-- Step 1 (blank first): the words `[t] ++ w'` and `[n] ++ w'` have the same left run and right runs
that differ by `g(w') • u'`, `g(w') = v' · run B y w'.reverse`. -/
theorem blank_first (A B : Lt → Mx) (x y u' v' ξ : V) (Z : Fin 3 → V → V → Prop)
    (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBt : ∀ i j, B (none, true) i j = B (none, false) i j + u' i * v' j)
    (hbl : run A x [(none, true)] = ξ) (hξ : run A x [(none, false)] = ξ)
    (w' : List Lt) (c : Fin 3) (ht : test ((none, true) :: w')) :
    (ok w' c → dot v' (run B y w'.reverse) ≠ 0 ∧ ¬ Z c (run A ξ w') u') ∧
    (¬ ok w' c → dot v' (run B y w'.reverse) ≠ 0 → Z c (run A ξ w') u') := by
  have e1 : ∀ b : Bool, run A x ((none, b) :: w') = run A ξ w' := by
    intro b
    cases b
    · show run A (run A x [(none, false)]) w' = _
      rw [hξ]
    · show run A (run A x [(none, true)]) w' = _
      rw [hbl]
  have e2 : ∀ e : Lt, run B y (e :: w').reverse = mul (B e) (run B y w'.reverse) := by
    intro e
    simp only [run, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have htn : test ((none, false) :: w') := by simpa [test] using ht
  have hn := hw ((none, false) :: w') c htn
  have htt := hw ((none, true) :: w') c ht
  rw [e1, e2] at hn htt
  have hno : ¬ ok ((none, false) :: w') c := by simp [ok]
  have hto : ok ((none, true) :: w') c ↔ ok w' c := by simp [ok]
  have hZn : Z c (run A ξ w') (mul (B (none, false)) (run B y w'.reverse)) := by
    by_contra h
    exact hno (hn.1 h)
  have hr := mul_r1 (B (none, false)) (B (none, true)) u' v' (run B y w'.reverse) hBt
  constructor
  · intro hok
    have hnz : ¬ Z c (run A ξ w') (mul (B (none, true)) (run B y w'.reverse)) := htt.2 (hto.2 hok)
    constructor
    · intro hg
      apply hnz
      refine (hZr c _).of_eq _ 1 1 0 one_ne_zero hZn hZn (fun i => ?_)
      rw [hr i, hg]; ring
    · intro hz
      apply hnz
      refine (hZr c _).of_eq _ 1 1 (dot v' (run B y w'.reverse)) one_ne_zero hZn hz (fun i => ?_)
      rw [hr i]; ring
  · intro hok hg
    have hz : Z c (run A ξ w') (mul (B (none, true)) (run B y w'.reverse)) := by
      by_contra h
      exact hok (hto.1 (htt.1 h))
    refine (hZr c _).of_eq _ (dot v' (run B y w'.reverse)) 1 (-1) hg hz hZn (fun i => ?_)
    rw [hr i]; ring

/-! ### LEMMA BL -/

/-- **LEMMA BL** (left blank blind at `x`).  `Z c a b` reads "the score tensor of colour `c` built from
the left vector `a` and the right vector `b` lies in the span of colour `c`"; it only has to be `Sat` in
each argument.  Colours: `c0` = the colour whose `A`-toggle is `u ⊗ (·)`, the other colours have
`A`-toggle `(·) ⊗ v`; `c1 ≠ c0` has `B`-toggle `u' ⊗ (·)`; `c2` is the third colour.  Words used: one blank
first plus at most two letters, and the blank-free `[K c1]`, `[D c1]`, `[K c1, K c2]`, `[D c1, K c2]`. -/
theorem BL (A B : Lt → Mx) (x y u v u' v' v0 m : V) (c0 c1 c2 : Fin 3)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (Z : Fin 3 → V → V → Prop)
    (hZl : ∀ c b, Sat (fun a => Z c a b)) (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hAt : ∀ i j, A (none, true) i j = A (none, false) i j + u i * v j)
    (hBt : ∀ i j, B (none, true) i j = B (none, false) i j + u' i * v' j)
    (hA0 : ∀ i j, A (some c0, true) i j = A (some c0, false) i j + u i * v0 j)
    (hAr : ∀ c, c ≠ c0 → ∃ r : V, ∀ i j, A (some c, true) i j = A (some c, false) i j + r i * v j)
    (hB1 : ∀ i j, B (some c1, true) i j = B (some c1, false) i j + u' i * m j)
    (hbl : run A x [(none, true)] = run A x [(none, false)]) : False := by
  have hall := fin3_cover c0 c1 c2 h01 h02 h12
  obtain ⟨ξ, hξ⟩ : ∃ ξ : V, run A x [(none, false)] = ξ := ⟨_, rfl⟩
  rw [hξ] at hbl
  have S1 := blank_first A B x y u' v' ξ Z hZr hw hBt hbl hξ
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → V, ∀ j, mul (A (some j, false)) ξ = e j := ⟨fun j => _, fun j => rfl⟩
  -- step 2: the blank-first facts
  have F0 : ∀ c, ¬ Z c ξ u' := fun c => ((S1 [] c tt0).1 (ok0 c)).2
  have F2 : ∀ j, ¬ Z j (e j) u' := fun j => by
    rw [← he j]
    exact ((S1 [(some j, false)] j (tt1 _ _)).1 ((okK j j).2 rfl)).2
  have F1 : ∀ c j, c ≠ j → Z c (e j) u' := fun c j hcj => by
    rw [← he j]
    exact (S1 [(some j, false)] c (tt1 _ _)).2 (fun h => hcj ((okK j c).1 h).symm)
      ((S1 [(some j, false)] j (tt1 _ _)).1 ((okK j j).2 rfl)).1
  have F4 : ∀ i j, ¬ Z j (mul (A (some i, true)) (e j)) u' := fun i j => by
    rw [← he j]
    exact ((S1 [(some j, false), (some i, true)] j (tt2 _ _ _ _)).1 ((okKD j i j).2 rfl)).2
  have F3 : ∀ i c j, c ≠ j → Z c (mul (A (some i, true)) (e j)) u' := fun i c j hcj => by
    rw [← he j]
    exact (S1 [(some j, false), (some i, true)] c (tt2 _ _ _ _)).2
      (fun h => hcj ((okKD j i c).1 h).symm)
      ((S1 [(some j, false), (some i, true)] j (tt2 _ _ _ _)).1 ((okKD j i j).2 rfl)).1
  have F5 : ∀ i c j, c ≠ j → Z c (mul (A (some j, false)) (mul (A (some i, true)) ξ)) u' :=
    fun i c j hcj =>
      (S1 [(some i, true), (some j, false)] c (tt2 _ _ _ _)).2 (fun h => hcj ((okDK i j c).1 h).symm)
        ((S1 [(some i, true), (some j, false)] j (tt2 _ _ _ _)).1 ((okDK i j j).2 rfl)).1
  have F6 : ∀ i c, ¬ Z c (mul (A (some i, true)) ξ) u' := fun i c =>
    ((S1 [(some i, true)] c (tt1 _ _)).1 (okD i c)).2
  -- membership = vanishing of a functional
  have hψ : ∀ c w, Z c w u' ↔ dot (psi e c) w = 0 := by
    refine vec3 ?_ ?_ ?_ <;> intro w
    · rw [psi_dot0]
      exact sat_iff (hZl 0 u') (F1 0 1 (by decide)) (F1 0 2 (by decide)) (F0 0)
        (sat_nonpar (hZl 2 u') (hZl 1 u') (F1 2 1 (by decide)) (F2 2) (F2 1)) w
    · rw [psi_dot1]
      exact sat_iff (hZl 1 u') (F1 1 2 (by decide)) (F1 1 0 (by decide)) (F0 1)
        (sat_nonpar (hZl 0 u') (hZl 2 u') (F1 0 2 (by decide)) (F2 0) (F2 2)) w
    · rw [psi_dot2]
      exact sat_iff (hZl 2 u') (F1 2 0 (by decide)) (F1 2 1 (by decide)) (F0 2)
        (sat_nonpar (hZl 1 u') (hZl 0 u') (F1 1 0 (by decide)) (F2 1) (F2 0)) w
  have hdiag := psi_diag e
  have hE : det3 (e 0) (e 1) (e 2) ≠ 0 := by
    intro h
    apply F2 0
    rw [hψ, hdiag 0, h]
  obtain ⟨E, hEd⟩ : ∃ E : ℤ, det3 (e 0) (e 1) (e 2) = E := ⟨_, rfl⟩
  have hE' : E ≠ 0 := hEd ▸ hE
  have hoff : ∀ k j, k ≠ j → dot (psi e k) (e j) = 0 := fun k j h => (hψ k _).1 (F1 k j h)
  have hξk : ∀ k, dot (psi e k) ξ ≠ 0 := fun k h => F0 k ((hψ k _).2 h)
  have hΔ : ∀ i k, dot (psi e k) (mul (A (some i, true)) (e k)) ≠ 0 := fun i k h =>
    F4 i k ((hψ k _).2 h)
  have LE : ∀ i k w, E * dot (psi e k) (mul (A (some i, true)) w)
      = dot (psi e k) (mul (A (some i, true)) (e k)) * dot (psi e k) w := by
    intro i k w
    refine lefteig e (psi e k) (A (some i, true)) E _ hE (fun j => ?_) w
    by_cases hjk : j = k
    · subst hjk
      rw [hdiag j, hEd]; ring
    · rw [hoff k j (Ne.symm hjk), (hψ k _).1 (F3 i k j (Ne.symm hjk))]; ring
  -- step 3: every A(D i) is scalar
  have RT : ∀ i j k k', j ≠ c0 → k ≠ j → k' ≠ j →
      dot (psi e k') (mul (A (some i, true)) (e k')) = dot (psi e k) (mul (A (some i, true)) (e k)) := by
    intro i j k k' hj hk hk'
    obtain ⟨r, hr⟩ := hAr j hj
    have p1 := dot_r1 (A (some j, false)) (A (some j, true)) r v ξ hr (psi e k)
    have p2 := dot_r1 (A (some j, false)) (A (some j, true)) r v ξ hr (psi e k')
    have q1 := dot_r1 (A (some j, false)) (A (some j, true)) r v (mul (A (some i, true)) ξ) hr (psi e k)
    have q2 := dot_r1 (A (some j, false)) (A (some j, true)) r v (mul (A (some i, true)) ξ) hr (psi e k')
    rw [he j, hoff k j hk, zero_add] at p1
    rw [he j, hoff k' j hk', zero_add] at p2
    rw [(hψ k _).1 (F5 i k j hk), zero_add] at q1
    rw [(hψ k' _).1 (F5 i k' j hk'), zero_add] at q2
    have hpq : dot (psi e k) (mul (A (some j, true)) ξ)
          * dot (psi e k') (mul (A (some j, true)) (mul (A (some i, true)) ξ))
        = dot (psi e k') (mul (A (some j, true)) ξ)
          * dot (psi e k) (mul (A (some j, true)) (mul (A (some i, true)) ξ)) := by
      rw [p1, p2, q1, q2]; ring
    exact ratio E hpq (LE j k ξ) (LE j k' ξ) (LE j k _) (LE j k' _) (LE i k ξ) (LE i k' ξ)
      (hΔ j k) (hΔ j k') (hξk k) (hξk k')
  have hΔeq : ∀ i k, dot (psi e k) (mul (A (some i, true)) (e k))
      = dot (psi e c0) (mul (A (some i, true)) (e c0)) := by
    intro i k
    rcases hall k with h | h | h
    · rw [h]
    · rw [h]; exact RT i c2 c0 c1 (Ne.symm h02) h02 h12
    · rw [h]; exact RT i c1 c0 c2 (Ne.symm h01) h01 (Ne.symm h12)
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin 3 → ℤ, ∀ i, dot (psi e c0) (mul (A (some i, true)) (e c0)) = δ i :=
    ⟨fun i => _, fun i => rfl⟩
  have hδ0 : ∀ i, δ i ≠ 0 := fun i => hδ i ▸ hΔ i c0
  have SC : ∀ i w t, E * mul (A (some i, true)) w t = δ i * w t := by
    intro i w t
    obtain ⟨g, hg⟩ : ∃ g : V, ∀ s, g s = E * mul (A (some i, true)) w s - δ i * w s :=
      ⟨fun s => _, fun s => rfl⟩
    have hd : ∀ k, dot (psi e k) g = 0 := by
      intro k
      have h1 := LE i k w
      rw [hΔeq i k, hδ i] at h1
      have h2 : dot (psi e k) g
          = E * dot (psi e k) (mul (A (some i, true)) w) - δ i * dot (psi e k) w := by
        simp only [dot, Fin.sum_univ_three, hg]; ring
      rw [h2, h1]; ring
    have hc := cramer_vec e g t
    rw [hd 0, hd 1, hd 2, hEd] at hc
    have h3 : E * g t = 0 := by rw [hc]; ring
    have h4 := (mul_eq_zero.mp h3).resolve_left hE'
    rw [hg] at h4
    linarith
  -- step 4: v · x = 0, so x is a common eigenvector
  have hvx : dot v x = 0 := by
    by_contra hvx
    have hu : ∀ i, u i = 0 := by
      intro i
      have h1 := mul_r1 (A (none, false)) (A (none, true)) u v x hAt i
      have h3 : mul (A (none, true)) x = ξ := hbl
      have h4 : mul (A (none, false)) x = ξ := hξ
      rw [h3, h4] at h1
      have h5 : dot v x * u i = 0 := by linarith
      exact (mul_eq_zero.mp h5).resolve_left hvx
    apply F6 c0 c1
    refine (hZl c1 u').of_eq _ 1 1 0 one_ne_zero (F1 c1 c0 (Ne.symm h01)) (F1 c1 c0 (Ne.symm h01))
      (fun i => ?_)
    have h1 := mul_r1 (A (some c0, false)) (A (some c0, true)) u v0 ξ hA0 i
    rw [hu i, he c0] at h1
    rw [h1]; ring
  have HK : ∀ j, j ≠ c0 → ∀ t, E * mul (A (some j, false)) x t = δ j * x t := by
    intro j hj t
    obtain ⟨r, hr⟩ := hAr j hj
    have h1 := mul_r1 (A (some j, false)) (A (some j, true)) r v x hr t
    rw [hvx, zero_mul, add_zero] at h1
    rw [← h1]
    exact SC j x t
  have U1 : ∀ c b, Z c (mul (A (some c1, false)) x) b ↔ Z c x b := fun c b =>
    (hZl c b).scale_iff E (δ c1) hE' (hδ0 c1) _ _ (HK c1 (Ne.symm h01))
  have U1' : ∀ c b, Z c (mul (A (some c1, true)) x) b ↔ Z c x b := fun c b =>
    (hZl c b).scale_iff E (δ c1) hE' (hδ0 c1) _ _ (SC c1 x)
  have U2 : ∀ c b, Z c (mul (A (some c2, false)) (mul (A (some c1, false)) x)) b ↔ Z c x b :=
    fun c b => (hZl c b).scale_iff (E * E) (δ c1 * δ c2) (mul_ne_zero hE' hE')
      (mul_ne_zero (hδ0 c1) (hδ0 c2)) _ _ (fun t => by
        have h1 := mul_scale (A (some c2, false)) E (δ c1) _ _ (HK c1 (Ne.symm h01)) t
        have h2 := HK c2 (Ne.symm h02) t
        linear_combination E * h1 + δ c1 * h2)
  have U2' : ∀ c b, Z c (mul (A (some c2, false)) (mul (A (some c1, true)) x)) b ↔ Z c x b :=
    fun c b => (hZl c b).scale_iff (E * E) (δ c1 * δ c2) (mul_ne_zero hE' hE')
      (mul_ne_zero (hδ0 c1) (hδ0 c2)) _ _ (fun t => by
        have h1 := mul_scale (A (some c2, false)) E (δ c1) _ _ (SC c1 x) t
        have h2 := HK c2 (Ne.symm h02) t
        linear_combination E * h1 + δ c1 * h2)
  -- step 5: the right side
  have G1 : Z c0 x (mul (B (some c1, false)) y) := by
    have h := hw [(some c1, false)] c0 (t1 _ _)
    refine (U1 c0 (mul (B (some c1, false)) y)).1 ?_
    by_contra hn
    exact h01 ((okK c1 c0).1 (h.1 hn)).symm
  have G2 : ∀ c, c ≠ c1 → Z c x (mul (B (some c1, false)) (mul (B (some c2, false)) y)) := by
    intro c hc
    have h := hw [(some c1, false), (some c2, false)] c (t2 _ _ _ _)
    refine (U2 c (mul (B (some c1, false)) (mul (B (some c2, false)) y))).1 ?_
    by_contra hn
    exact hc ((okKK c1 c2 c).1 (h.1 hn)).1.symm
  have G3a : Z c0 x (mul (B (some c1, true)) (mul (B (some c2, false)) y)) := by
    have h := hw [(some c1, true), (some c2, false)] c0 (t2 _ _ _ _)
    refine (U2' c0 (mul (B (some c1, true)) (mul (B (some c2, false)) y))).1 ?_
    by_contra hn
    exact h02 ((okDK c1 c2 c0).1 (h.1 hn)).symm
  have G3b : ¬ Z c2 x (mul (B (some c1, true)) (mul (B (some c2, false)) y)) := by
    have h := hw [(some c1, true), (some c2, false)] c2 (t2 _ _ _ _)
    intro hz
    exact h.2 ((okDK c1 c2 c2).2 rfl)
      ((U2' c2 (mul (B (some c1, true)) (mul (B (some c2, false)) y))).2 hz)
  have G4 : ¬ Z c0 x (mul (B (some c1, true)) y) := by
    have h := hw [(some c1, true)] c0 (t1 _ _)
    intro hz
    exact h.2 (okD c1 c0) ((U1' c0 (mul (B (some c1, true)) y)).2 hz)
  have hb : ∀ t, mul (B (some c1, true)) (mul (B (some c2, false)) y) t
      = mul (B (some c1, false)) (mul (B (some c2, false)) y) t
        + dot m (mul (B (some c2, false)) y) * u' t :=
    mul_r1 (B (some c1, false)) (B (some c1, true)) u' m _ hB1
  have hz : ∀ t, mul (B (some c1, true)) y t = mul (B (some c1, false)) y t + dot m y * u' t :=
    mul_r1 (B (some c1, false)) (B (some c1, true)) u' m _ hB1
  by_cases hm : dot m (mul (B (some c2, false)) y) = 0
  · apply G3b
    refine (hZr c2 x).of_eq _ 1 1 0 one_ne_zero (G2 c2 (Ne.symm h12)) (G2 c2 (Ne.symm h12))
      (fun t => ?_)
    rw [hb t, hm]; ring
  · apply G4
    have hq := (hZr c0 x).comb (dot m y) (-(dot m y)) _ _ G3a (G2 c0 h01)
    refine (hZr c0 x).of_eq _ (dot m (mul (B (some c2, false)) y))
      (dot m (mul (B (some c2, false)) y)) 1 hm G1 hq (fun t => ?_)
    rw [hz t, hb t]; ring

/-- **LEMMA BL, mirror** (right blank blind at `y`; the blank is the LAST letter of the words used).
Colours: `c0` = the colour whose `B`-toggle is `u' ⊗ (·)`, the other colours have `B`-toggle `(·) ⊗ v'`;
`c1 ≠ c0` has `A`-toggle `u ⊗ (·)`. -/
theorem BL_right (A B : Lt → Mx) (x y u v u' v' v0 m : V) (c0 c1 c2 : Fin 3)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (Z : Fin 3 → V → V → Prop)
    (hZl : ∀ c b, Sat (fun a => Z c a b)) (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hAt : ∀ i j, A (none, true) i j = A (none, false) i j + u i * v j)
    (hBt : ∀ i j, B (none, true) i j = B (none, false) i j + u' i * v' j)
    (hB0 : ∀ i j, B (some c0, true) i j = B (some c0, false) i j + u' i * v0 j)
    (hBr : ∀ c, c ≠ c0 → ∃ r : V, ∀ i j, B (some c, true) i j = B (some c, false) i j + r i * v' j)
    (hA1 : ∀ i j, A (some c1, true) i j = A (some c1, false) i j + u i * m j)
    (hbl : run B y [(none, true)] = run B y [(none, false)]) : False :=
  BL B A y x u' v' u v v0 m c0 c1 c2 h01 h02 h12 (fun c a b => Z c b a)
    (fun c b => hZr c b) (fun c a => hZl c a)
    (fun w c ht => by
      have h := hw w.reverse c ((test_rev w).2 ht)
      rw [List.reverse_reverse, ok_rev] at h
      exact h)
    hBt hAt hB0 hBr hA1 hbl

/-! ### the `fit` / `cut` shapes of the layout-99 pieces -/

def Fit (A : Lt → Mx) (r p : Fin 3 → ℕ) : Prop :=
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

def proj (p : V) (i : Fin 3) (x : V) (a : Fin 3) : ℤ := p i*x a - p a*x i

def tens (p q : V) (i j : Fin 3) (a b : V) : Fin 3 × Fin 3 → ℚ :=
  fun s => ((proj p i a s.1 * proj q j b s.2 : ℤ) : ℚ)

def Cut (U W : List Lt → V) (c : Fin 3) (n : ℕ) : Prop :=
  ∃ (p q : V) (i j : Fin 3) (S : Finset (List Lt)),
  let v := fun (w : List Lt) (a : Fin 3 × Fin 3) => ((proj p i (U w) a.1 * proj q j (W w) a.2 : ℤ) : ℚ);
  p i ≠ 0 ∧ q j ≠ 0 ∧ S.card = n ∧ (∀ w ∈ S, test w ∧ ¬ ok w c) ∧
    LinearIndependent ℚ (fun w : S => v w.val) ∧
    ∀ w, test w → (v w ∉ Submodule.span ℚ (Set.range fun u : S => v u.val) ↔ ok w c)

/-- the three toggle shapes of a width-one (`r c = 1`) fit. -/
theorem Fit.toggle {A : Lt → Mx} {r p : Fin 3 → ℕ} (h : Fit A r p) :
    ∃ u v : V, (∀ i j, A (none, true) i j = A (none, false) i j + u i * v j) ∧
      (∀ c, r c = 1 → p c = 1 →
        ∃ v0 : V, ∀ i j, A (some c, true) i j = A (some c, false) i j + u i * v0 j) ∧
      (∀ c, r c = 1 → p c = 0 →
        ∃ r' : V, ∀ i j, A (some c, true) i j = A (some c, false) i j + r' i * v j) := by
  obtain ⟨u, v, ht, hc⟩ := h
  refine ⟨u, v, ht, ?_, ?_⟩
  · intro c hr hp
    obtain ⟨a, b, h, H⟩ := hc c
    refine ⟨fun j => v j + h 0 * b 0 j, fun i j => ?_⟩
    have e := (H i j).2
    rw [hr, hp] at e
    simp at e
    show A (some c, true) i j = A (some c, false) i j + u i * (v j + h 0 * b 0 j)
    linear_combination e
  · intro c hr hp
    obtain ⟨a, b, h, H⟩ := hc c
    refine ⟨fun i => u i + h 0 * a 0 i, fun i j => ?_⟩
    have e := (H i j).2
    rw [hr, hp] at e
    simp at e
    show A (some c, true) i j = A (some c, false) i j + (u i + h 0 * a 0 i) * v j
    linear_combination e

theorem tens_left (p q : V) (i j : Fin 3) (Sp : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) (b : V) :
    Sat (fun a => tens p q i j a b ∈ Sp) where
  zero := by
    show tens p q i j (fun _ => 0) b ∈ Sp
    have h : tens p q i j (fun _ => 0) b = 0 := by
      funext s; simp [tens, proj]
    rw [h]; exact Sp.zero_mem
  comb := by
    intro s t a a' ha ha'
    show tens p q i j (fun k => s * a k + t * a' k) b ∈ Sp
    have h : tens p q i j (fun k => s * a k + t * a' k) b
        = (s : ℚ) • tens p q i j a b + (t : ℚ) • tens p q i j a' b := by
      funext z
      simp only [tens, proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [h]; exact Sp.add_mem (Sp.smul_mem _ ha) (Sp.smul_mem _ ha')
  sat := by
    intro k a hk h
    show tens p q i j a b ∈ Sp
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have h2 : tens p q i j a b = ((k : ℚ)⁻¹) • tens p q i j (fun n => k * a n) b := by
      funext z
      simp only [tens, proj, Pi.smul_apply, smul_eq_mul]
      rw [eq_inv_mul_iff_mul_eq₀ hk']
      push_cast; ring
    rw [h2]; exact Sp.smul_mem _ h

theorem tens_right (p q : V) (i j : Fin 3) (Sp : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) (a : V) :
    Sat (fun b => tens p q i j a b ∈ Sp) where
  zero := by
    show tens p q i j a (fun _ => 0) ∈ Sp
    have h : tens p q i j a (fun _ => 0) = 0 := by
      funext s; simp [tens, proj]
    rw [h]; exact Sp.zero_mem
  comb := by
    intro s t b b' hb hb'
    show tens p q i j a (fun k => s * b k + t * b' k) ∈ Sp
    have h : tens p q i j a (fun k => s * b k + t * b' k)
        = (s : ℚ) • tens p q i j a b + (t : ℚ) • tens p q i j a b' := by
      funext z
      simp only [tens, proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [h]; exact Sp.add_mem (Sp.smul_mem _ hb) (Sp.smul_mem _ hb')
  sat := by
    intro k b hk h
    show tens p q i j a b ∈ Sp
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have h2 : tens p q i j a b = ((k : ℚ)⁻¹) • tens p q i j a (fun n => k * b n) := by
      funext z
      simp only [tens, proj, Pi.smul_apply, smul_eq_mul]
      rw [eq_inv_mul_iff_mul_eq₀ hk']
      push_cast; ring
    rw [h2]; exact Sp.smul_mem _ h

/-- Layout 99 (A fit r111 p100, B fit r111 p010, `cut` form, any `n`): no witness has the LEFT blank
blind at `x`. -/
theorem piece_left (A B : Lt → Mx) (x y : V) (n : ℕ)
    (hfA : Fit A ![1,1,1] ![1,0,0]) (hfB : Fit B ![1,1,1] ![0,1,0])
    (hbl : run A x [(none, true)] = run A x [(none, false)])
    (hcut : ∀ c, Cut (run A x) (fun w : List Lt => run B y w.reverse) c n) : False := by
  obtain ⟨u, v, hAt, hA0, hAr⟩ := hfA.toggle
  obtain ⟨u', v', hBt, hB0, -⟩ := hfB.toggle
  obtain ⟨v0, hv0⟩ := hA0 0 rfl rfl
  obtain ⟨m, hm⟩ := hB0 1 rfl rfl
  have hr1 : ∀ c : Fin 3, (![1,1,1] : Fin 3 → ℕ) c = 1 := by decide
  have hp0 : ∀ c : Fin 3, c ≠ 0 → (![1,0,0] : Fin 3 → ℕ) c = 0 := by decide
  simp only [Cut] at hcut
  choose p q i j S g1 g2 g3 g4 g5 hW using hcut
  exact BL A B x y u v u' v' v0 m 0 1 2 (by decide) (by decide) (by decide)
    (fun c a b => tens (p c) (q c) (i c) (j c) a b ∈ Submodule.span ℚ (Set.range fun s : S c =>
      tens (p c) (q c) (i c) (j c) (run A x s.val) (run B y s.val.reverse)))
    (fun c b => tens_left _ _ _ _ _ b) (fun c a => tens_right _ _ _ _ _ a)
    (fun w c ht => hW c w ht) hAt hBt hv0 (fun c hc => hAr c (hr1 c) (hp0 c hc)) hm hbl

/-- Layout 99 (same shapes): no witness has the RIGHT blank blind at `y`. -/
theorem piece_right (A B : Lt → Mx) (x y : V) (n : ℕ)
    (hfA : Fit A ![1,1,1] ![1,0,0]) (hfB : Fit B ![1,1,1] ![0,1,0])
    (hbl : run B y [(none, true)] = run B y [(none, false)])
    (hcut : ∀ c, Cut (run A x) (fun w : List Lt => run B y w.reverse) c n) : False := by
  obtain ⟨u, v, hAt, hA0, -⟩ := hfA.toggle
  obtain ⟨u', v', hBt, hB0, hBr⟩ := hfB.toggle
  obtain ⟨v0, hv0⟩ := hB0 1 rfl rfl
  obtain ⟨m, hm⟩ := hA0 0 rfl rfl
  have hr1 : ∀ c : Fin 3, (![1,1,1] : Fin 3 → ℕ) c = 1 := by decide
  have hp0 : ∀ c : Fin 3, c ≠ 1 → (![0,1,0] : Fin 3 → ℕ) c = 0 := by decide
  simp only [Cut] at hcut
  choose p q i j S g1 g2 g3 g4 g5 hW using hcut
  exact BL_right A B x y u v u' v' v0 m 1 0 2 (by decide) (by decide) (by decide)
    (fun c a b => tens (p c) (q c) (i c) (j c) a b ∈ Submodule.span ℚ (Set.range fun s : S c =>
      tens (p c) (q c) (i c) (j c) (run A x s.val) (run B y s.val.reverse)))
    (fun c b => tens_left _ _ _ _ _ b) (fun c a => tens_right _ _ _ _ _ a)
    (fun w c ht => hW c w ht) hAt hBt hv0 (fun c hc => hBr c (hr1 c) (hp0 c hc)) hm hbl


/-! ### bilinear-score glue (w5 2026-12-25, ded3033b12d4 form) -/

def bil (C : Mx) (a b : V) : ℤ := ∑ i, ∑ j, C i j * a i * b j

theorem bil_eq (C : Mx) (a b : V) : bil C a b =
    C 0 0 * a 0 * b 0 + C 0 1 * a 0 * b 1 + C 0 2 * a 0 * b 2 +
    (C 1 0 * a 1 * b 0 + C 1 1 * a 1 * b 1 + C 1 2 * a 1 * b 2) +
    (C 2 0 * a 2 * b 0 + C 2 1 * a 2 * b 1 + C 2 2 * a 2 * b 2) := by
  simp only [bil, Fin.sum_univ_three]

theorem bilL (C : Mx) (b : V) : Sat (fun a => bil C a b = 0) where
  zero := by rw [bil_eq]; simp
  comb := by
    intro s t a a' ha ha'
    rw [bil_eq] at ha ha' ⊢
    linear_combination s * ha + t * ha'
  sat := by
    intro k a hk h
    rw [bil_eq] at h ⊢
    have : k * (C 0 0 * a 0 * b 0 + C 0 1 * a 0 * b 1 + C 0 2 * a 0 * b 2 +
      (C 1 0 * a 1 * b 0 + C 1 1 * a 1 * b 1 + C 1 2 * a 1 * b 2) +
      (C 2 0 * a 2 * b 0 + C 2 1 * a 2 * b 1 + C 2 2 * a 2 * b 2)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left hk

theorem bilR (C : Mx) (a : V) : Sat (fun b => bil C a b = 0) where
  zero := by rw [bil_eq]; simp
  comb := by
    intro s t b b' hb hb'
    rw [bil_eq] at hb hb' ⊢
    linear_combination s * hb + t * hb'
  sat := by
    intro k b hk h
    rw [bil_eq] at h ⊢
    have : k * (C 0 0 * a 0 * b 0 + C 0 1 * a 0 * b 1 + C 0 2 * a 0 * b 2 +
      (C 1 0 * a 1 * b 0 + C 1 1 * a 1 * b 1 + C 1 2 * a 1 * b 2) +
      (C 2 0 * a 2 * b 0 + C 2 1 * a 2 * b 1 + C 2 2 * a 2 * b 2)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left hk

/-- Layout 99 with one bilinear score per colour: neither blank may be blind. -/
theorem bil_blind (A B : Lt → Mx) (x y : V) (C : Fin 3 → Mx)
    (hfA : Fit A ![1,1,1] ![1,0,0]) (hfB : Fit B ![1,1,1] ![0,1,0])
    (hw : ∀ w : List Lt, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
      ((∑ i : Fin 3, ∑ j : Fin 3, C c i j * run A x w i * run B y w.reverse j) ≠ 0 ↔
        ∀ e ∈ w, e.2 = true ∨ e.1 = some c))
    (hbl : run A x [(none, true)] = run A x [(none, false)] ∨
      run B y [(none, true)] = run B y [(none, false)]) : False := by
  obtain ⟨u, v, hAt, hA0, hAr⟩ := hfA.toggle
  obtain ⟨u', v', hBt, hB0, hBr⟩ := hfB.toggle
  have hr1 : ∀ c : Fin 3, (![1,1,1] : Fin 3 → ℕ) c = 1 := by decide
  have hW : ∀ (w : List Lt) (c : Fin 3), test w →
      (¬ (fun c a b => bil (C c) a b = 0) c (run A x w) (run B y w.reverse) ↔ ok w c) :=
    fun w c ht => hw w ht.1 ht.2 c
  rcases hbl with hbl | hbl
  · obtain ⟨v0, hv0⟩ := hA0 0 rfl rfl
    obtain ⟨m, hm⟩ := hB0 1 rfl rfl
    have hp0 : ∀ c : Fin 3, c ≠ 0 → (![1,0,0] : Fin 3 → ℕ) c = 0 := by decide
    exact BL A B x y u v u' v' v0 m 0 1 2 (by decide) (by decide) (by decide)
      (fun c a b => bil (C c) a b = 0) (fun c b => bilL (C c) b) (fun c a => bilR (C c) a)
      hW hAt hBt hv0 (fun c hc => hAr c (hr1 c) (hp0 c hc)) hm hbl
  · obtain ⟨v0, hv0⟩ := hB0 1 rfl rfl
    obtain ⟨m, hm⟩ := hA0 0 rfl rfl
    have hp0 : ∀ c : Fin 3, c ≠ 1 → (![0,1,0] : Fin 3 → ℕ) c = 0 := by decide
    exact BL_right A B x y u v u' v' v0 m 1 0 2 (by decide) (by decide) (by decide)
      (fun c a b => bil (C c) a b = 0) (fun c b => bilL (C c) b) (fun c a => bilR (C c) a)
      hW hAt hBt hv0 (fun c hc => hBr c (hr1 c) (hp0 c hc)) hm hbl

end L99BL

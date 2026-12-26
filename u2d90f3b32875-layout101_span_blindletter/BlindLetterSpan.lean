
namespace W5A367
open L99BL

/-- three vectors, each outside its own colour's saturated set and inside the other two colours' sets,
are linearly independent (`det3 ≠ 0`). -/
theorem indep3 (P : Fin 3 → V → Prop) (hP : ∀ c, Sat (P c)) (f : Fin 3 → V)
    (hin : ∀ c j, c ≠ j → P c (f j)) (hout : ∀ c, ¬ P c (f c)) : det3 (f 0) (f 1) (f 2) ≠ 0 := by
  intro hd
  have hnp : ¬ Par (f 1) (f 2) :=
    sat_nonpar (hP 2) (hP 1) (hin 2 1 (by decide)) (hout 2) (hout 1)
  have hd' : det3 (f 1) (f 2) (f 0) = 0 := by
    have : det3 (f 1) (f 2) (f 0) = det3 (f 0) (f 1) (f 2) := by simp only [det3]; ring
    rw [this, hd]
  exact hout 0 (sat_plane (hP 0) (hin 0 1 (by decide)) (hin 0 2 (by decide)) hnp hd')

theorem det3_mul (M : Mx) (hM : Matrix.det (Matrix.of M) = 0) (a b c : V) :
    det3 (mul M a) (mul M b) (mul M c) = 0 := by
  rw [Matrix.det_fin_three] at hM
  simp only [Matrix.of_apply] at hM
  have : det3 (mul M a) (mul M b) (mul M c) =
      (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0
        + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) * det3 a b c := by
    simp only [det3, mul, Fin.sum_univ_three]; ring
  rw [this]
  have hM' : M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0
        + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 = 0 := hM
  rw [hM', zero_mul]

/-- **LEMMA IBL** (left blank blind at `x`, span-type score, some `A(D i0)` singular): words
`[N±, K j, D i0]`.  The vectors `f j = g_j • A(D i0) A(K j) ξ` lie in the plane `Im A(D i0)` but are
independent by the word conditions. -/
theorem IBL (A B : Lt → Mx) (x y u' v' : V) (i0 : Fin 3) (Z : Fin 3 → V → V → Prop)
    (hZl : ∀ c b, Sat (fun a => Z c a b)) (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBt : ∀ i j, B (none, true) i j = B (none, false) i j + u' i * v' j)
    (hbl : run A x [(none, true)] = run A x [(none, false)])
    (hdet : Matrix.det (Matrix.of (A (some i0, true))) = 0) : False := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : V, run A x [(none, false)] = ξ := ⟨_, rfl⟩
  rw [hξ] at hbl
  have S1 := blank_first A B x y u' v' ξ Z hZr hw hBt hbl hξ
  let wd : Fin 3 → List Lt := fun j => [(some j, false), (some i0, true)]
  let g : Fin 3 → ℤ := fun j => dot v' (run B y (wd j).reverse)
  let b : Fin 3 → V := fun j i => g j * mul (A (some j, false)) ξ i
  let f : Fin 3 → V := fun j => mul (A (some i0, true)) (b j)
  have hf : ∀ j i, f j i = g j * run A ξ (wd j) i := by
    intro j i
    show (∑ k, A (some i0, true) i k * (g j * mul (A (some j, false)) ξ k)) =
      g j * ∑ k, A (some i0, true) i k * mul (A (some j, false)) ξ k
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  have hout : ∀ c, ¬ Z c (f c) u' := by
    intro c hz
    have h := (S1 (wd c) c (tt2 _ _ _ _)).1 ((okKD c i0 c).2 rfl)
    apply h.2
    apply (hZl c u').sat (g c) _ h.1
    have : (fun i => g c * run A ξ (wd c) i) = f c := funext fun i => (hf c i).symm
    rw [this]; exact hz
  have hin : ∀ c j, c ≠ j → Z c (f j) u' := by
    intro c j hcj
    by_cases hg : g j = 0
    · have h0 : f j = fun _ => 0 := funext fun i => by rw [hf, hg, zero_mul]
      rw [h0]; exact (hZl c u').zero
    · have h := (S1 (wd j) c (tt2 _ _ _ _)).2 (fun h => hcj ((okKD j i0 c).1 h).symm) hg
      exact (hZl c u').of_eq (f j) 1 (g j) 0 one_ne_zero h h (fun i => by rw [hf]; ring)
  have hind := indep3 (fun c a => Z c a u') (fun c => hZl c u') f hin hout
  exact hind (det3_mul _ hdet (b 0) (b 1) (b 2))

end W5A367

namespace W5A367
open L99BL

/-- blind LETTER first (left reader blind to the toggle of colour `c` at `x`): for every other colour
`c' ≠ c`, the words `[D c] ++ w'` and `[K c] ++ w'` share the left run and their right runs differ by
`g(w') • α`, `g(w') = β · run B y w'.reverse`. -/
theorem letter_first (A B : Lt → Mx) (x y α β ξ : V) (c : Fin 3) (Z : Fin 3 → V → V → Prop)
    (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBc : ∀ i j, B (some c, true) i j = B (some c, false) i j + α i * β j)
    (hbl : run A x [(some c, true)] = ξ) (hξ : run A x [(some c, false)] = ξ)
    (w' : List Lt) (c' : Fin 3) (hcc : c' ≠ c) (ht : test ((some c, true) :: w')) :
    (ok w' c' → dot β (run B y w'.reverse) ≠ 0 ∧ ¬ Z c' (run A ξ w') α) ∧
    (¬ ok w' c' → dot β (run B y w'.reverse) ≠ 0 → Z c' (run A ξ w') α) := by
  have e1 : ∀ b : Bool, run A x ((some c, b) :: w') = run A ξ w' := by
    intro b
    cases b
    · show run A (run A x [(some c, false)]) w' = _
      rw [hξ]
    · show run A (run A x [(some c, true)]) w' = _
      rw [hbl]
  have e2 : ∀ e : Lt, run B y (e :: w').reverse = mul (B e) (run B y w'.reverse) := by
    intro e
    simp only [run, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have htn : test ((some c, false) :: w') := by simpa [test] using ht
  have hn := hw ((some c, false) :: w') c' htn
  have htt := hw ((some c, true) :: w') c' ht
  rw [e1, e2] at hn htt
  have hno : ¬ ok ((some c, false) :: w') c' := by
    simp only [ok, List.mem_cons, forall_eq_or_imp, not_and]
    intro h; exfalso
    rcases h with h | h
    · exact Bool.false_ne_true h
    · exact hcc (Option.some.inj h).symm
  have hto : ok ((some c, true) :: w') c' ↔ ok w' c' := by simp [ok]
  have hZn : Z c' (run A ξ w') (mul (B (some c, false)) (run B y w'.reverse)) := by
    by_contra h
    exact hno (hn.1 h)
  have hr := mul_r1 (B (some c, false)) (B (some c, true)) α β (run B y w'.reverse) hBc
  constructor
  · intro hok
    have hnz : ¬ Z c' (run A ξ w') (mul (B (some c, true)) (run B y w'.reverse)) := htt.2 (hto.2 hok)
    constructor
    · intro hg
      apply hnz
      refine (hZr c' _).of_eq _ 1 1 0 one_ne_zero hZn hZn (fun i => ?_)
      rw [hr i, hg]; ring
    · intro hz
      apply hnz
      refine (hZr c' _).of_eq _ 1 1 (dot β (run B y w'.reverse)) one_ne_zero hZn hz (fun i => ?_)
      rw [hr i]; ring
  · intro hok hg
    have hz : Z c' (run A ξ w') (mul (B (some c, true)) (run B y w'.reverse)) := by
      by_contra h
      exact hok (hto.1 (htt.1 h))
    refine (hZr c' _).of_eq _ (dot β (run B y w'.reverse)) 1 (-1) hg hz hZn (fun i => ?_)
    rw [hr i]; ring

end W5A367

namespace W5A367
open L99BL

/-- two colours' saturated sets cut a plane (spanned by `a`, `b`) in the two lines through `b`
and through `a`: a vector of that plane lying in both sets is zero. -/
theorem plane2 {P1 P2 : V → Prop} (h1 : Sat P1) (h2 : Sat P2) {a b f : V}
    (hb1 : P1 b) (ha1 : ¬ P1 a) (ha2 : P2 a) (hb2 : ¬ P2 b) (hf1 : P1 f) (hf2 : P2 f)
    (hd : det3 a b f = 0) : ∀ i, f i = 0 := by
  have hnp : ¬ Par a b := sat_nonpar h2 h1 ha2 hb2 ha1
  have hN : dot (crs a b) (crs a b) ≠ 0 := by
    intro hN
    apply hnp
    simp only [dot, Fin.sum_univ_three, crs0, crs1, crs2] at hN
    have s0 := mul_self_nonneg (a 1 * b 2 - a 2 * b 1)
    have s1 := mul_self_nonneg (a 2 * b 0 - a 0 * b 2)
    have s2 := mul_self_nonneg (a 0 * b 1 - a 1 * b 0)
    have y0 := mul_self_eq_zero.mp (show (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) = 0 by linarith)
    have y1 := mul_self_eq_zero.mp (show (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) = 0 by linarith)
    have y2 := mul_self_eq_zero.mp (show (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) = 0 by linarith)
    refine vec3 (vec3 ?_ ?_ ?_) (vec3 ?_ ?_ ?_) (vec3 ?_ ?_ ?_) <;> linarith
  set N := dot (crs a b) (crs a b)
  set s := dot f (crs b (crs a b))
  set t := dot f (crs (crs a b) a)
  have hp : ∀ i, N * f i = s * a i + t * b i := fun i => by
    have := plane_id a b f i
    rw [hd, zero_mul, add_zero] at this
    exact this
  -- s = 0 from P1
  have hs : s = 0 := by
    by_contra hs
    apply ha1
    refine h1.of_eq a s N (-t) hs hf1 hb1 (fun i => ?_)
    have := hp i; linarith
  have ht : t = 0 := by
    by_contra ht
    apply hb2
    refine h2.of_eq b t N (-s) ht hf2 ha2 (fun i => ?_)
    have := hp i; linarith
  intro i
  have := hp i
  rw [hs, ht, zero_mul, zero_mul, add_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hN

end W5A367

namespace W5A367
open L99BL

/-- blind letter `c` at `x`, `A(D i0)` singular, `c1`, `c2` the other colours: for a middle letter `e`
whose word `[e, D i0]` is wrong for both `c1` and `c2`, `g_e • A(D i0) A(e) ξ = 0`. -/
theorem letter_plane (A B : Lt → Mx) (x y α β ξ : V) (c c1 c2 i0 : Fin 3) (Z : Fin 3 → V → V → Prop)
    (hZl : ∀ c b, Sat (fun a => Z c a b)) (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBc : ∀ i j, B (some c, true) i j = B (some c, false) i j + α i * β j)
    (hbl : run A x [(some c, true)] = ξ) (hξ : run A x [(some c, false)] = ξ)
    (h1 : c1 ≠ c) (h2 : c2 ≠ c) (h12 : c1 ≠ c2)
    (hdet : Matrix.det (Matrix.of (A (some i0, true))) = 0)
    (e : Lt) (ht : test [(some c, true), e, (some i0, true)])
    (he1 : ¬ ok [e, (some i0, true)] c1) (he2 : ¬ ok [e, (some i0, true)] c2) :
    ∀ i, dot β (run B y [e, (some i0, true)].reverse) * run A ξ [e, (some i0, true)] i = 0 := by
  have LF := letter_first A B x y α β ξ c Z hZr hw hBc hbl hξ
  let g : Lt → ℤ := fun e => dot β (run B y [e, (some i0, true)].reverse)
  let f : Lt → V := fun e i => g e * run A ξ [e, (some i0, true)] i
  have hmul : ∀ e, f e = mul (A (some i0, true)) (fun i => g e * mul (A e) ξ i) := by
    intro e; funext i
    show g e * (∑ k, A (some i0, true) i k * mul (A e) ξ k) = _
    simp only [mul]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  -- membership facts
  have tK : ∀ j : Fin 3, test [(some c, true), (some j, false), (some i0, true)] := fun j => by
    simp [test]
  have inn : ∀ (e : Lt) (c' : Fin 3), c' ≠ c → test [(some c, true), e, (some i0, true)] →
      ¬ ok [e, (some i0, true)] c' → Z c' (f e) α := by
    intro e c' hc' ht' hno
    by_cases hg : g e = 0
    · have h0 : f e = fun _ => 0 := funext fun i => by show g e * _ = 0; rw [hg, zero_mul]
      rw [h0]; exact (hZl c' α).zero
    · have h := (LF [e, (some i0, true)] c' hc' ht').2 hno hg
      exact (hZl c' α).of_eq (f e) 1 (g e) 0 one_ne_zero h h (fun i => by show 1 * (g e * _) = _; ring)
  have out : ∀ (e : Lt) (c' : Fin 3), c' ≠ c → test [(some c, true), e, (some i0, true)] →
      ok [e, (some i0, true)] c' → ¬ Z c' (f e) α := by
    intro e c' hc' ht' hok hz
    have h := (LF [e, (some i0, true)] c' hc' ht').1 hok
    exact h.2 ((hZl c' α).sat (g e) _ h.1 hz)
  have okK : ∀ j c' : Fin 3, ok [(some j, false), (some i0, true)] c' ↔ j = c' := fun j c' => okKD j i0 c'
  have a1 : ¬ Z c1 (f (some c1, false)) α := out _ c1 h1 (tK c1) ((okK c1 c1).2 rfl)
  have a2 : Z c2 (f (some c1, false)) α :=
    inn _ c2 h2 (tK c1) (fun h => h12 ((okK c1 c2).1 h))
  have b1 : Z c1 (f (some c2, false)) α :=
    inn _ c1 h1 (tK c2) (fun h => h12 ((okK c2 c1).1 h).symm)
  have b2 : ¬ Z c2 (f (some c2, false)) α := out _ c2 h2 (tK c2) ((okK c2 c2).2 rfl)
  have hd : det3 (f (some c1, false)) (f (some c2, false)) (f e) = 0 := by
    rw [hmul, hmul, hmul]; exact det3_mul _ hdet _ _ _
  exact plane2 (hZl c1 α) (hZl c2 α) b1 a1 a2 b2 (inn e c1 h1 ht he1) (inn e c2 h2 ht he2) hd

end W5A367

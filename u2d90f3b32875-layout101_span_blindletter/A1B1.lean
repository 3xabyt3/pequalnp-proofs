
namespace W5A1
open L99BL

/-- Principle P (case `A(D2) = A(K2)` as matrices, blind letter 2 at `x`, `B(D2) = B(K2) + α β^T`):
`g(w') = β · run B y w'.reverse` vanishes when `w'` is wrong for a colour `c' ≠ 2` but its
copy `w'D` with the same left run is ok for `c'`. -/
theorem P0 (A B : Lt → Mx) (x y α β ξ : V) (Z : Fin 3 → V → V → Prop)
    (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBc : ∀ i j, B (some 2, true) i j = B (some 2, false) i j + α i * β j)
    (hbl : run A x [(some 2, true)] = ξ) (hξ : run A x [(some 2, false)] = ξ)
    (w' wD : List Lt) (c' : Fin 3) (hc : c' ≠ 2) (hrun : run A ξ wD = run A ξ w')
    (ht : test ((some 2, true) :: w')) (htD : test ((some 2, true) :: wD))
    (hno : ¬ ok w' c') (hok : ok wD c') : dot β (run B y w'.reverse) = 0 := by
  have LF := W5A367.letter_first A B x y α β ξ 2 Z hZr hw hBc hbl hξ
  have h1 := (LF wD c' hc htD).1 hok
  rw [hrun] at h1
  by_contra hg
  exact h1.2 ((LF w' c' hc ht).2 hno hg)

/-- **Lemma A1** (Opus consult on a3679426558d, formalised): `β^T B(K2)` kills `y`, `B(K1) y`, `B(K2) y`. -/
theorem A1 (A B : Lt → Mx) (x y α β ξ : V) (Z : Fin 3 → V → V → Prop)
    (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBc : ∀ i j, B (some 2, true) i j = B (some 2, false) i j + α i * β j)
    (hbl : run A x [(some 2, true)] = ξ) (hξ : run A x [(some 2, false)] = ξ)
    (hA2 : A (some 2, true) = A (some 2, false)) :
    dot β (run B y [(some 2, false)]) = 0 ∧
    dot β (run B y [(some 1, false), (some 2, false)]) = 0 ∧
    dot β (run B y [(some 2, false), (some 2, false)]) = 0 := by
  have P := P0 A B x y α β ξ Z hZr hw hBc hbl hξ
  refine ⟨?_, ?_, ?_⟩
  · have := P [(some 2, false)] [(some 2, true)] 0 (by decide)
      (by simp only [run, List.foldl_cons, List.foldl_nil, hA2])
      (by simp [test]) (by simp [test]) (by simp [ok]) (by simp [ok])
    simpa using this
  · have := P [(some 2, false), (some 1, false)] [(some 2, true), (some 1, false)] 1 (by decide)
      (by simp only [run, List.foldl_cons, List.foldl_nil, hA2])
      (by simp [test]) (by simp [test]) (by simp [ok]) (by simp [ok])
    simpa using this
  · have := P [(some 2, false), (some 2, false)] [(some 2, true), (some 2, true)] 0 (by decide)
      (by simp only [run, List.foldl_cons, List.foldl_nil, hA2])
      (by simp [test]) (by simp [test]) (by simp [ok]) (by simp [ok])
    simpa using this

/-- three independent vectors (`det3 ≠ 0`) killed by `φ` force `φ = 0`. -/
theorem kill3 (e : Fin 3 → V) (φ : V) (hE : det3 (e 0) (e 1) (e 2) ≠ 0)
    (h0 : dot φ (e 0) = 0) (h1 : dot φ (e 1) = 0) (h2 : dot φ (e 2) = 0) : ∀ i, φ i = 0 := by
  intro i
  have key : ∀ l : V, det3 (e 0) (e 1) (e 2) * dot φ l = 0 := by
    intro l
    rw [cramer (e 0) (e 1) (e 2) l φ, h0, h1, h2]; ring
  have hl := key (fun j => if j = i then 1 else 0)
  have : dot φ (fun j => if j = i then 1 else 0) = φ i := by
    fin_cases i <;> simp [dot, Fin.sum_univ_three]
  rw [this] at hl
  exact (mul_eq_zero.mp hl).resolve_left hE

end W5A1

namespace W5B1
open L99BL

/-- **Lemma B1** (Opus consult on a3679426558d, formalised): blind letter `c ∈ {0,1}` at `x`
(`B(D c) = B(K c) + α β^T`), `A(D2) = A(K2) + μ v^T`, `cs` the third colour (`≠ c, 2`): then
`v · A(K2) ξ = 0`, i.e. at `e2 = A(K2) ξ` the colour-2 letter is blind too.
Words `[D c] ++ w'` with `w' = [D2], [K2], [K2,D2], [K2,K2]`. -/
theorem B1 (A B : Lt → Mx) (x y α β ξ μ v : V) (c cs : Fin 3) (Z : Fin 3 → V → V → Prop)
    (hZl : ∀ c b, Sat (fun a => Z c a b)) (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBc : ∀ i j, B (some c, true) i j = B (some c, false) i j + α i * β j)
    (hbl : run A x [(some c, true)] = ξ) (hξ : run A x [(some c, false)] = ξ)
    (hc2 : (2 : Fin 3) ≠ c) (hcs : cs ≠ c) (hcs2 : cs ≠ 2)
    (hA2 : ∀ i j, A (some 2, true) i j = A (some 2, false) i j + μ i * v j) :
    dot v (mul (A (some 2, false)) ξ) = 0 := by
  have LF := W5A367.letter_first A B x y α β ξ c Z hZr hw hBc hbl hξ
  have P := hZl cs α
  have r1 : ∀ e, run A ξ [e] = mul (A e) ξ := fun e => rfl
  have r2 : ∀ e e', run A ξ [e, e'] = mul (A e') (mul (A e) ξ) := fun e e' => rfl
  -- [D2] ok for cs
  have hD := ((LF [(some 2, true)] cs hcs (by simp [test])).1 (by simp [ok])).2
  -- [K2]: ok for 2 (g ≠ 0), wrong for cs
  have gK := ((LF [(some 2, false)] 2 hc2 (by simp [test])).1 (by simp [ok])).1
  have hK := (LF [(some 2, false)] cs hcs (by simp [test])).2 (by simp [ok, Ne.symm hcs2]) gK
  have gKD := ((LF [(some 2, false), (some 2, true)] 2 hc2 (by simp [test])).1 (by simp [ok])).1
  have hKD := (LF [(some 2, false), (some 2, true)] cs hcs (by simp [test])).2
    (by simp [ok, Ne.symm hcs2]) gKD
  have gKK := ((LF [(some 2, false), (some 2, false)] 2 hc2 (by simp [test])).1 (by simp [ok])).1
  have hKK := (LF [(some 2, false), (some 2, false)] cs hcs (by simp [test])).2
    (by simp [ok, Ne.symm hcs2]) gKK
  rw [r1] at hD hK
  rw [r2] at hKD hKK
  set e2 := mul (A (some 2, false)) ξ
  have m1 := mul_r1 (A (some 2, false)) (A (some 2, true)) μ v ξ hA2
  have m2 := mul_r1 (A (some 2, false)) (A (some 2, true)) μ v e2 hA2
  by_contra ht
  have hμ : Z cs μ α := P.of_eq μ (dot v e2) 1 (-1) ht hKD hKK (fun i => by rw [m2 i]; ring)
  exact hD (P.of_eq _ 1 1 (dot v ξ) one_ne_zero hK hμ (fun i => by rw [m1 i]; ring))

end W5B1

namespace W5LI
open L99BL

theorem cyc_id (a b c : V) (i : Fin 3) :
    crs b c i * a j + crs c a i * b j + crs a b i * c j = if i = j then det3 a b c else 0 := by
  fin_cases i <;> fin_cases j <;> simp [crs0, crs1, crs2, det3] <;> ring

/-- `LinearIndependent ℤ ![a, b, c]` in `ℤ³` gives `det3 a b c ≠ 0`. -/
theorem det3_ne_of_li (a b c : V) (h : LinearIndependent ℤ ![a, b, c]) : det3 a b c ≠ 0 := by
  rw [Fintype.linearIndependent_iff] at h
  intro hd
  have rel : ∀ g : Fin 3 → ℤ, (∀ j, g 0 * a j + g 1 * b j + g 2 * c j = 0) → ∀ i, g i = 0 := by
    intro g hg
    apply h g
    funext j
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply]
    exact hg j
  -- some cross-product coordinate nonzero
  by_cases hx : ∃ i, ¬ (crs b c i = 0 ∧ crs c a i = 0 ∧ crs a b i = 0)
  · obtain ⟨i, hi⟩ := hx
    have := rel ![crs b c i, crs c a i, crs a b i] (fun j => by
      have e := cyc_id a b c i (j := j)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [e, hd]; simp)
    apply hi
    exact ⟨by simpa using this 0, by simpa using this 1, by simpa using this 2⟩
  · push Not at hx
    by_cases ha : ∃ i, a i ≠ 0
    · obtain ⟨i, hi⟩ := ha
      have := rel ![-(b i), a i, 0] (fun j => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        simp only [crs0, crs1, crs2] at h0 h1 h2
        fin_cases i <;> fin_cases j <;> simp <;> linarith [h0.2.2, h1.2.2, h2.2.2])
      exact hi (by simpa using this 1)
    · push Not at ha
      have := rel ![1, 0, 0] (fun j => by simp [ha j])
      simpa using this 0

end W5LI

namespace W5LS
open L99BL

/-- blind letter `c` at `x`, `B(D c) = B(K c) + α β^T`: for the blind colour itself, a word `w'` that is
wrong for `c` and has `β · run B y w'.reverse ≠ 0` puts `run A ξ w'` into `M_c = {a | Z c a α}`. -/
theorem letter_self (A B : Lt → Mx) (x y α β ξ : V) (c : Fin 3) (Z : Fin 3 → V → V → Prop)
    (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBc : ∀ i j, B (some c, true) i j = B (some c, false) i j + α i * β j)
    (hbl : run A x [(some c, true)] = ξ) (hξ : run A x [(some c, false)] = ξ)
    (w' : List Lt) (ht : test ((some c, true) :: w')) (hno : ¬ ok w' c)
    (hg : dot β (run B y w'.reverse) ≠ 0) : Z c (run A ξ w') α := by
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
  have hn := hw ((some c, false) :: w') c htn
  have htt := hw ((some c, true) :: w') c ht
  rw [e1, e2] at hn htt
  have hn1 : ¬ ok ((some c, false) :: w') c := by
    intro h; exact hno (fun e he => h e (List.mem_cons_of_mem _ he))
  have hn2 : ¬ ok ((some c, true) :: w') c := by
    intro h; exact hno (fun e he => h e (List.mem_cons_of_mem _ he))
  have z1 : Z c (run A ξ w') (mul (B (some c, false)) (run B y w'.reverse)) := by
    by_contra h; exact hn1 (hn.1 h)
  have z2 : Z c (run A ξ w') (mul (B (some c, true)) (run B y w'.reverse)) := by
    by_contra h; exact hn2 (htt.1 h)
  have hr := mul_r1 (B (some c, false)) (B (some c, true)) α β (run B y w'.reverse) hBc
  exact (hZr c _).of_eq α (dot β (run B y w'.reverse)) 1 (-1) hg z2 z1 (fun i => by rw [hr i]; ring)

end W5LS

namespace W5A2
open L99BL

/-- case (a) (blind colour 2): `M_2 = {a | Z 2 a α}` contains `A(K j) ξ` and `A(D0) A(K j) ξ` for `j = 0, 1`
(words `[K j]`, `[K j, D0]`: wrong for 2, ok for `j`, so `g ≠ 0` by `letter_first`). -/
theorem M2_mem (A B : Lt → Mx) (x y α β ξ : V) (Z : Fin 3 → V → V → Prop)
    (hZr : ∀ c a, Sat (fun b => Z c a b))
    (hw : ∀ (w : List Lt) (c : Fin 3), test w → (¬ Z c (run A x w) (run B y w.reverse) ↔ ok w c))
    (hBc : ∀ i j, B (some 2, true) i j = B (some 2, false) i j + α i * β j)
    (hbl : run A x [(some 2, true)] = ξ) (hξ : run A x [(some 2, false)] = ξ)
    (j : Fin 3) (hj : j ≠ 2) :
    Z 2 (run A ξ [(some j, false)]) α ∧ Z 2 (run A ξ [(some j, false), (some 0, true)]) α := by
  have LF := W5A367.letter_first A B x y α β ξ 2 Z hZr hw hBc hbl hξ
  have LS := W5LS.letter_self A B x y α β ξ 2 Z hZr hw hBc hbl hξ
  constructor
  · exact LS _ (by simp [test]) (by simp [ok, hj])
      ((LF [(some j, false)] j hj (by simp [test])).1 (by simp [ok])).1
  · exact LS _ (by simp [test]) (by simp [ok, hj])
      ((LF [(some j, false), (some 0, true)] j hj (by simp [test])).1 (by simp [ok])).1

end W5A2

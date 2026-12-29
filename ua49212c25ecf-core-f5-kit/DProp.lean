import Mathlib

/-!
Certificate-free D layer for R_F5(perm_5) CORE pairs (w5 2026-12-29, a49212c25ecf; Opus lead L-PROP).
Equations c0 * x u + c1 * x v = h over ZMod 5 in 18 unknowns. `run` propagates (one unknown left -> fix it,
none left -> residual must be 0); `run_sound`: if `run` returns `none` (dead) the system has no solution.
-/

namespace DProp

abbrev F := ZMod 5

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

structure Eqn where
  u : Fin 18
  c0 : F
  v : Fin 18
  c1 : F
  h : F

def Holds (x : Fin 18 → F) (e : Eqn) : Prop := e.c0 * x e.u + e.c1 * x e.v = e.h

abbrev St := Fin 18 → Option F

def Inv (x : Fin 18 → F) (s : St) : Prop := ∀ i a, s i = some a → x i = a

def term (s : St) (c : F) (i : Fin 18) : Option F :=
  if c = 0 then some 0 else (s i).map (fun a => c * a)

def step (s : St) (e : Eqn) : Option St :=
  match term s e.c0 e.u, term s e.c1 e.v with
  | some a, some b => if e.h - a - b = 0 then some s else none
  | none, some b => some (Function.update s e.u (some ((e.h - b) * e.c0⁻¹)))
  | some a, none => some (Function.update s e.v (some ((e.h - a) * e.c1⁻¹)))
  | none, none => some s

def pass (s : St) (es : List Eqn) : Option St := es.foldlM step s

def run : Nat → St → List Eqn → Option St
  | 0, s, _ => some s
  | n + 1, s, es => (pass s es).bind (fun s' => run n s' es)

theorem term_some {x : Fin 18 → F} {s : St} (hs : Inv x s) {c : F} {i : Fin 18} {a : F}
    (h : term s c i = some a) : c * x i = a := by
  unfold term at h
  split_ifs at h with hc
  · simp at h; subst h; simp [hc]
  · cases hsi : s i with
    | none => simp [hsi] at h
    | some b => simp [hsi] at h; rw [hs i b hsi]; exact h

theorem term_none {s : St} {c : F} {i : Fin 18} (h : term s c i = none) : c ≠ 0 := by
  unfold term at h; split_ifs at h with hc; simp at h; exact hc

theorem field_solve {c t h b : F} (hc : c ≠ 0) (he : c * t + b = h) : t = (h - b) * c⁻¹ := by
  have : c * t = h - b := by rw [← he]; ring
  rw [← this, mul_comm c t, mul_assoc, mul_inv_cancel₀ hc, mul_one]

theorem inv_update {x : Fin 18 → F} {s : St} (hs : Inv x s) (j : Fin 18) (a : F) (hx : x j = a) :
    Inv x (Function.update s j (some a)) := by
  intro i b hb
  by_cases hij : i = j
  · subst hij; simp at hb; rw [hx, hb]
  · rw [Function.update_of_ne hij] at hb; exact hs i b hb

theorem step_sound {x : Fin 18 → F} {s : St} (hs : Inv x s) {e : Eqn} (he : Holds x e) :
    ∃ s', step s e = some s' ∧ Inv x s' := by
  unfold Holds at he
  unfold step
  cases hu : term s e.c0 e.u with
  | some a =>
    have ha := term_some hs hu
    cases hv : term s e.c1 e.v with
    | some b =>
      have hb := term_some hs hv
      simp only
      have : e.h - a - b = 0 := by rw [← ha, ← hb, ← he]; ring
      exact ⟨s, by simp [this], hs⟩
    | none =>
      have hc := term_none hv
      refine ⟨_, rfl, inv_update hs _ _ ?_⟩
      exact field_solve hc (by rw [← ha]; rw [add_comm] at he; linear_combination he)
  | none =>
    have hc := term_none hu
    cases hv : term s e.c1 e.v with
    | some b =>
      have hb := term_some hs hv
      refine ⟨_, rfl, inv_update hs _ _ ?_⟩
      exact field_solve hc (by rw [← hb]; exact he)
    | none => exact ⟨s, rfl, hs⟩

theorem pass_sound {x : Fin 18 → F} (es : List Eqn) (hall : ∀ e ∈ es, Holds x e) :
    ∀ s, Inv x s → ∃ s', pass s es = some s' ∧ Inv x s' := by
  induction es with
  | nil => intro s hs; exact ⟨s, rfl, hs⟩
  | cons e es ih =>
    intro s hs
    obtain ⟨s1, h1, hs1⟩ := step_sound hs (hall e (by simp))
    obtain ⟨s2, h2, hs2⟩ := ih (fun e' he' => hall e' (by simp [he'])) s1 hs1
    refine ⟨s2, ?_, hs2⟩
    unfold pass at h2 ⊢
    simp [List.foldlM, h1, h2]

theorem run_sound {x : Fin 18 → F} (es : List Eqn) (hall : ∀ e ∈ es, Holds x e) :
    ∀ n s, Inv x s → run n s es ≠ none := by
  intro n
  induction n with
  | zero => intro s _; simp [run]
  | succ n ih =>
    intro s hs
    obtain ⟨s', h1, hs'⟩ := pass_sound es hall s hs
    simp only [run, h1, Option.bind_some]
    exact ih s' hs'

/-- main brick: a dead propagation (from the empty state) refutes the equation system -/
theorem no_solution (es : List Eqn) (n : Nat) (hdead : run n (fun _ => none) es = none) :
    ¬ ∃ x : Fin 18 → F, ∀ e ∈ es, Holds x e := by
  rintro ⟨x, hall⟩
  exact run_sound es hall n (fun _ => none) (by intro i a h; simp at h) hdead

/-- smoke test: x0 = 1 and x0 = 2 is refuted by decide -/
example : ¬ ∃ x : Fin 18 → F, ∀ e ∈ [⟨0, 1, 9, 0, 1⟩, ⟨0, 1, 9, 0, 2⟩], Holds x e :=
  no_solution _ 2 (by decide +kernel)

end DProp

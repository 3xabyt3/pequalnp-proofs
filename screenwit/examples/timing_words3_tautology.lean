import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 1000000

namespace SWAAC59602

def Am : Option (Fin 3) × Bool → Fin 3 → Fin 3 → ℤ
  | (none, false) => ![![-1, -1, -1], ![-1, -1, -1], ![-1, -1, -1]]
  | (none, true) => ![![0, -2, 0], ![0, -2, 0], ![0, -2, 0]]
  | (some c, false) => ![![![-1, -1, -1], ![-1, -1, -1], ![0, 1, 0]], ![![-2, 0, -2], ![1, -3, 1], ![0, -2, 0]], ![![-1, -1, -1], ![-1, -1, -1], ![-1, -1, -1]]] c
  | (some c, true) => ![![![-4, -16, -4], ![-4, -16, -4], ![-1, -4, -1]], ![![-2, 0, -2], ![1, -3, 1], ![0, -2, 0]], ![![0, -2, 0], ![0, -2, 0], ![0, -2, 0]]] c

def Bm : Option (Fin 3) × Bool → Fin 3 → Fin 3 → ℤ
  | (none, false) => ![![-2, -1, -1], ![-2, -1, -1], ![-2, -1, -1]]
  | (none, true) => ![![0, 0, 0], ![0, 0, 0], ![2, 1, 1]]
  | (some c, false) => ![![![-2, -1, -1], ![-2, -1, -1], ![-2, -1, -1]], ![![-1, 0, 0], ![-3, -2, -2], ![-2, -1, -1]], ![![-4, -1, -1], ![0, -1, -1], ![0, -1, -1]]] c
  | (some c, true) => ![![![0, 0, 0], ![0, 0, 0], ![2, 1, 1]], ![![-1, 0, 0], ![1, 0, 0], ![2, 1, 1]], ![![-4, -1, -1], ![2, -1, -1], ![3, -1, -1]]] c

def x0 : Fin 3 → ℤ := ![0, 1, 0]
def y0 : Fin 3 → ℤ := ![1, 0, 0]
def P0 : Fin 3 → Fin 2 → Fin 3 → ℤ := ![![![1, 1, -2], ![1, 1, 0]], ![![-1, 1, 0], ![-1, 1, -1]], ![![0, 1, 1], ![0, 0, 0]]]
def Q0 : Fin 3 → Fin 2 → Fin 3 → ℤ := ![![![1, 0, 1], ![0, 1, -1]], ![![1, 0, 2], ![0, 1, -1]], ![![1, 1, -2], ![0, 0, 0]]]

end SWAAC59602

open SWAAC59602 in
theorem SWTest.timingL3 : ¬ (let I := Fin 3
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
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  x 0 = 0 ∧
  fit A ![2,1,0] ![1,1,0] ∧ fit B ![0,1,2] ![0,0,1] ∧
  ¬(∀ i j, A (none,false) i j = 0) ∧
  ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let z := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (z ≠ 0 ↔ z ≠ 0)) := by
  intro H
  apply H
  clear H
  exact ⟨Am, Bm, x0, y0, P0, Q0, ⟨by decide +kernel, ⟨![-1, -1, -1], ![-1, 1, -1], by decide +kernel, by
      intro c; fin_cases c
      exacts [⟨![![-1, -1, -1], ![1, 1, 0]], ![![-1, -2, -1], ![-1, -2, -1]], ![-2, -2], by decide +kernel⟩, ⟨![![1, -2, -1], ![0, 0, 0]], ![![-1, 1, -1], ![0, 0, 0]], ![-1, 0], by decide +kernel⟩, ⟨![![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0]], ![0, 0], by decide +kernel⟩]⟩, ⟨![-1, -1, -2], ![-2, -1, -1], by decide +kernel, by
      intro c; fin_cases c
      exacts [⟨![![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0]], ![0, 0], by decide +kernel⟩, ⟨![![-1, 1, 0], ![0, 0, 0]], ![![-1, -1, -1], ![0, 0, 0]], ![-1, 0], by decide +kernel⟩, ⟨![![1, -1, -1], ![-1, 1, 1]], ![![-1, -1, -1], ![1, -1, -1]], ![-1, -1], by decide +kernel⟩]⟩, by decide +kernel, by
      intro w
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩
      · beta_reduce; decide +kernel
      · revert a; beta_reduce; decide +kernel
      · revert a b; beta_reduce; decide +kernel
      · revert a b d; beta_reduce; decide +kernel
      · beta_reduce; intros
        first
          | (exfalso; simp only [List.length_cons] at *; omega)
          | (refine ⟨fun hl => ?_, fun hl => ?_⟩ <;> exfalso <;> simp only [List.length_cons] at hl <;> omega)
          | (exfalso; simp_all; done)⟩⟩

#print axioms SWTest.timingL3

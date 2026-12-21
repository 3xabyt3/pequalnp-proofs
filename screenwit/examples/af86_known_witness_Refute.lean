import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 1000000

namespace SWB8C273B1

def Am : Option (Fin 3) × Bool → Fin 3 → Fin 3 → ℤ
  | (none, false) => ![![0, 1, 0], ![-1, 1, 0], ![0, -1, 0]]
  | (none, true) => ![![0, -2, -2], ![-1, -2, -2], ![0, -10, -6]]
  | (some c, false) => ![![![1, 2, 0], ![-2, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![-1, 2, 0], ![0, 0, 0]], ![![0, 1, 0], ![-1, 1, 0], ![0, -2, 0]]] c
  | (some c, true) => ![![![1, -1, -2], ![-2, -3, -2], ![1, -9, -6]], ![![0, 0, 0], ![-1, -4, -4], ![0, -12, -8]], ![![0, -2, -2], ![-1, -2, -2], ![0, -20, -12]]] c

def Bm : Option (Fin 3) × Bool → Fin 3 → Fin 3 → ℤ
  | (none, false) => ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  | (none, true) => ![![-2, -4, 0], ![0, 0, 0], ![1, 2, 0]]
  | (some c, false) => ![![![0, -2, -1], ![0, -2, -1], ![0, 0, 0]], ![![0, 0, 0], ![0, -6, -2], ![0, 3, 1]], ![![0, 0, 0], ![4, -4, 2], ![0, 0, 0]]] c
  | (some c, true) => ![![![-1, -4, -1], ![1, 0, -1], ![1, 2, 0]], ![![-2, 8, 4], ![0, -6, -2], ![1, -1, -1]], ![![-2, -4, 0], ![4, -4, 2], ![1, 2, 0]]] c

def x0 : Fin 3 → ℤ := ![-1, 1, -1]
def y0 : Fin 3 → ℤ := ![2, -2, -1]
def P0 : Fin 3 → Fin 2 → Fin 3 → ℤ := ![![![-2, -1, -1], ![-2, 0, -1]], ![![1, -1, 1], ![1, 1, 2]], ![![0, 0, 1], ![0, 0, 0]]]
def Q0 : Fin 3 → Fin 2 → Fin 3 → ℤ := ![![![0, 0, 0], ![-1, 0, 0]], ![![0, 0, -1], ![0, 0, 1]], ![![1, -1, -2], ![0, 2, 0]]]

end SWB8C273B1

open SWB8C273B1 in
theorem SWTest.af86 : ¬ (let I := Fin 3
let V := I → ℤ
let M := Matrix I I ℤ
let L := Option I × Bool
let fit := fun (A : L → M) (p s : I → Bool) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c : I, ((A (some c,true)).det = 0 ↔ s c = true) ∧
    ∃ (a b : V) (h : ℤ), ∀ i j,
      A (some c,false) i j = A (none,false) i j + a i * b j ∧
      A (some c,true) i j = A (some c,false) i j +
        (if p c then u i else u i + h * a i) * (if p c then v j + h * b j else v j)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e => (A e).mulVec z) x
let out := fun (P : I → Fin 2 → V) (c : I) (z : V) (k : Fin 2) => ∑ i, P c k i * z i
let K := fun c : I => ((some c,false) : L)
let D := fun c : I => ((some c,true) : L)
let N : L := (none,false)
let J : L := (none,true)
let clean := fun (w : List L) (c : I) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c
let short := fun w : List L => w.length ≤ 2 ∧ (w.filter fun e => e.1.isNone).length ≤ 1
let score := fun A B x y P Q c (w : List L) =>
  ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k
let test := fun A B x y P Q => ∀ w, short w → ∀ c, (score A B x y P Q c w ≠ 0 ↔ clean w c)
let layout := fun A B => fit A ![true,false,false] ![false,true,false] ∧ fit B ![false,true,false] ![true,true,true]
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  layout A B ∧ (∀ c, ∃ i k j l, B (D c) i j * B (D c) k l ≠ B (D c) i l * B (D c) k j) ∧ test A B x y P Q) := by
  intro H
  apply H
  clear H
  exact ⟨Am, Bm, x0, y0, P0, Q0, ⟨⟨⟨![-1, -1, -3], ![0, 3, 2], by decide +kernel, by
      intro c; fin_cases c
      exacts [⟨by erw [Matrix.det_fin_three]; decide +kernel, ![1, -1, 1], ![1, 1, 0], 0, by decide +kernel⟩, ⟨by erw [Matrix.det_fin_three]; decide +kernel, ![-1, 1, 1], ![0, 1, 0], -1, by decide +kernel⟩, ⟨by erw [Matrix.det_fin_three]; decide +kernel, ![0, 0, -1], ![0, 1, 0], 3, by decide +kernel⟩]⟩, ⟨![2, 0, -1], ![-1, -2, 0], by decide +kernel, by
      intro c; fin_cases c
      exacts [⟨by erw [Matrix.det_fin_three]; decide +kernel, ![-1, -1, 0], ![0, 2, 1], 1, by decide +kernel⟩, ⟨by erw [Matrix.det_fin_three]; decide +kernel, ![0, 2, -1], ![0, -3, -1], -2, by decide +kernel⟩, ⟨by erw [Matrix.det_fin_three]; decide +kernel, ![0, -2, 0], ![-2, 2, -1], 0, by decide +kernel⟩]⟩⟩, by intro c; fin_cases c <;> decide +kernel, by
      intro w
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨d, w⟩⟩⟩
      · beta_reduce; decide +kernel
      · revert a; beta_reduce; decide +kernel
      · revert a b; beta_reduce; decide +kernel
      · beta_reduce; intros
        first
          | (exfalso; simp only [List.length_cons] at *; omega)
          | (refine ⟨fun hl => ?_, fun hl => ?_⟩ <;> exfalso <;> simp only [List.length_cons] at hl <;> omega)
          | (exfalso; simp_all; done)⟩⟩

#print axioms SWTest.af86

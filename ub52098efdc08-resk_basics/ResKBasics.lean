import Mathlib
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Defs.ProofComplexityResK

namespace W2ResK
open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

/-- every line of a Res(k) derivation is in the list; the tail of a derivation is a derivation -/
theorem tail {k : ℕ} {F : Set (KLine V)} {L : KLine V} {π : List (KLine V)}
    (h : IsResKDerivation k F (L :: π)) : IsResKDerivation k F π := by
  cases h <;> assumption

/-- monotone in the width bound -/
theorem mono_k {k k' : ℕ} (hk : k ≤ k') {F : Set (KLine V)} {π : List (KLine V)}
    (h : IsResKDerivation k F π) : IsResKDerivation k' F π := by
  induction h with
  | nil => exact .nil
  | ax _ hC hw ih => exact .ax ih hC (fun T hT => (hw T hT).trans hk)
  | weak _ hC hW hw ih => exact .weak ih hC hW (fun T hT => (hw T hT).trans hk)
  | andIntro _ hC hD hR hw ih => exact .andIntro ih hC hD hR (fun T hT => (hw T hT).trans hk)
  | andElim _ hC hR ih => exact .andElim ih hC hR
  | cut _ hC hD hR ih => exact .cut ih hC hD hR

/-- monotone in the axiom set -/
theorem mono_F {k : ℕ} {F F' : Set (KLine V)} (hF : F ⊆ F') {π : List (KLine V)}
    (h : IsResKDerivation k F π) : IsResKDerivation k F' π := by
  induction h with
  | nil => exact .nil
  | ax _ hC hw ih => exact .ax ih (hF hC) hw
  | weak _ hC hW hw ih => exact .weak ih hC hW hw
  | andIntro _ hC hD hR hw ih => exact .andIntro ih hC hD hR hw
  | andElim _ hC hR ih => exact .andElim ih hC hR
  | cut _ hC hD hR ih => exact .cut ih hC hD hR

/-- an extension step in the shape the WPHP pieces use: `σ` extends `π` -/
def Ext (k : ℕ) (F : Set (KLine V)) (π σ : List (KLine V)) (B : ℕ) : Prop :=
  IsResKDerivation k F σ ∧ π ⊆ σ ∧ σ.length ≤ π.length + B

theorem Ext.refl {k : ℕ} {F : Set (KLine V)} {π : List (KLine V)}
    (h : IsResKDerivation k F π) : Ext k F π π 0 := ⟨h, fun _ h => h, by simp⟩

theorem Ext.trans {k : ℕ} {F : Set (KLine V)} {π σ τ : List (KLine V)} {B C : ℕ}
    (h1 : Ext k F π σ B) (h2 : Ext k F σ τ C) : Ext k F π τ (B + C) :=
  ⟨h2.1, fun _ hx => h2.2.1 (h1.2.1 hx), by have := h1.2.2; have := h2.2.2; omega⟩

theorem Ext.mono {k : ℕ} {F : Set (KLine V)} {π σ : List (KLine V)} {B C : ℕ}
    (h : Ext k F π σ B) (hBC : B ≤ C) : Ext k F π σ C :=
  ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-- one weakening step: add a line `D ⊇ C` for a line `C` already derived -/
theorem Ext.weak {k : ℕ} {F : Set (KLine V)} {π : List (KLine V)} {C D : KLine V}
    (h : IsResKDerivation k F π) (hC : C ∈ π) (hCD : C ⊆ D) (hw : ∀ T ∈ D, T.card ≤ k) :
    Ext k F π (D :: π) 1 :=
  ⟨.weak h hC hCD hw, fun _ hx => List.mem_cons_of_mem _ hx, by simp⟩

/-- a derivation containing `∅` stays one when extended -/
theorem Ext.empty {k : ℕ} {F : Set (KLine V)} {π σ : List (KLine V)} {B : ℕ}
    (h : Ext k F π σ B) (he : (∅ : KLine V) ∈ π) : (∅ : KLine V) ∈ σ := h.2.1 he

end W2ResK

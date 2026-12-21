import Mathlib
/-!
# rup: kernel-checked RUP (LRAT without RAT) checker on Nat bitmasks (generic part)

Clauses are lists of literal codes `2 v` (variable `v` true) and `2 v + 1` (variable `v` false).
All clauses (the CNF first, then the proof's lemmas) sit in one binary tree `Tr` (Braun indexing,
lookup in `O(log m)` kernel steps).  A RUP step for clause number `i` with hint list `hs`:
start from the assignment falsifying the clause (two Nat masks `tA` = variables true,
`fA` = variables false), and for each hint `h < i` compute the hint clause's literals not yet
falsified (`rp`, `rn`, masks); both empty = conflict (step ok), exactly one bit = unit (assign it),
anything else = failure.  Only `Nat.land / lor / xor / beq / blt / pow / log2 / div / mod` run in the
kernel (GMP-accelerated), with explicit recursors (no well-founded recursion).

`unsat_of_check`: `check T cnf steps e = true` ⇒ no assignment satisfies every clause of `cnf`.
Kernel-only: the instance file proves `check … = true` by `decide +kernel`.
-/

namespace Rup

noncomputable section

inductive Tr where
  | lf : Tr
  | nd : Tr → List Nat → Tr → Tr

/-- Braun-style lookup: index 0 at the root, odd `i` → left child at `i / 2`,
even `i > 0` → right child at `i / 2 - 1`. -/
def get : Tr → Nat → List Nat :=
  @Tr.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ c _ ihl ihr i =>
      cond (Nat.beq i 0) c (cond (Nat.beq (i % 2) 1) (ihl (i / 2)) (ihr (i / 2 - 1))))

def posM : List Nat → Nat :=
  @List.rec Nat (fun _ => Nat) 0 (fun l _ ih => cond (Nat.beq (l % 2) 0) (ih ||| 2 ^ (l / 2)) ih)

def negM : List Nat → Nat :=
  @List.rec Nat (fun _ => Nat) 0 (fun l _ ih => cond (Nat.beq (l % 2) 1) (ih ||| 2 ^ (l / 2)) ih)

def single (x : Nat) : Bool := Nat.beq x (2 ^ Nat.log2 x)

/-- one hint, given its not-yet-falsified positive / negative literal masks `rp`, `rn` -/
def unitB (rp rn tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (Nat.beq rn 0)
    (or (Nat.beq rp 0) (and (single rp) (k (tA ||| rp) fA)))
    (and (Nat.beq rp 0) (and (single rn) (k tA (fA ||| rn))))

def stepB (p n tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  unitB (p ^^^ (p &&& fA)) (n ^^^ (n &&& tA)) tA fA k

def prop (T : Tr) (i : Nat) : List Nat → Nat → Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun h _ ih tA fA => and (Nat.blt h i) (stepB (posM (get T h)) (negM (get T h)) tA fA ih))

def rup (T : Tr) (i : Nat) (c : List Nat) (hs : List Nat) : Bool := prop T i hs (negM c) (posM c)

def go (T : Tr) : List (List Nat) → Nat → Bool :=
  @List.rec (List Nat) (fun _ => Nat → Bool) (fun _ => true)
    (fun hs _ ih i => and (rup T i (get T i) hs) (ih (i + 1)))

def leq : List Nat → List Nat → Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun b => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) b)
    (fun a _ ih b => @List.rec Nat (fun _ => Bool) false (fun x t _ => and (Nat.beq a x) (ih t)) b)

def agree (T : Tr) : List (List Nat) → Nat → Bool :=
  @List.rec (List Nat) (fun _ => Nat → Bool) (fun _ => true)
    (fun c _ ih i => and (leq (get T i) c) (ih (i + 1)))

def isNil : List Nat → Bool := @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false)

def check (T : Tr) (cnf : List (List Nat)) (steps : List (List Nat)) (k0 e : Nat) : Bool :=
  and (Nat.beq k0 cnf.length) (and (agree T cnf 0)
    (and (go T steps k0) (and (Nat.blt e (k0 + steps.length)) (isNil (get T e)))))

/-! ### semantics and soundness -/

/-- clause `c` is satisfied by `τ` -/
def SatL (τ : Nat → Bool) (c : List Nat) : Prop :=
  ∃ l ∈ c, (l % 2 = 0 ∧ τ (l / 2) = true) ∨ (l % 2 = 1 ∧ τ (l / 2) = false)

/-- the partial assignment `(tA, fA)` agrees with `τ` -/
def Agr (τ : Nat → Bool) (tA fA : Nat) : Prop :=
  ∀ v, (tA.testBit v = true → τ v = true) ∧ (fA.testBit v = true → τ v = false)

theorem posM_bit (v : Nat) : ∀ c : List Nat,
    (posM c).testBit v = true → ∃ l ∈ c, l % 2 = 0 ∧ l / 2 = v
  | [], h => by simp [posM] at h
  | l :: c, h => by
    change (cond (Nat.beq (l % 2) 0) (posM c ||| 2 ^ (l / 2)) (posM c)).testBit v = true at h
    cases hl : Nat.beq (l % 2) 0
    · rw [hl] at h
      obtain ⟨l', h1, h2⟩ := posM_bit v c h
      exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩
    · rw [hl] at h
      simp only [Bool.cond_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at h
      rcases h with h | h
      · obtain ⟨l', h1, h2⟩ := posM_bit v c h
        exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩
      · exact ⟨l, List.mem_cons_self, Nat.eq_of_beq_eq_true hl, h⟩

theorem negM_bit (v : Nat) : ∀ c : List Nat,
    (negM c).testBit v = true → ∃ l ∈ c, l % 2 = 1 ∧ l / 2 = v
  | [], h => by simp [negM] at h
  | l :: c, h => by
    change (cond (Nat.beq (l % 2) 1) (negM c ||| 2 ^ (l / 2)) (negM c)).testBit v = true at h
    cases hl : Nat.beq (l % 2) 1
    · rw [hl] at h
      obtain ⟨l', h1, h2⟩ := negM_bit v c h
      exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩
    · rw [hl] at h
      simp only [Bool.cond_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at h
      rcases h with h | h
      · obtain ⟨l', h1, h2⟩ := negM_bit v c h
        exact ⟨l', List.mem_cons_of_mem _ h1, h2⟩
      · exact ⟨l, List.mem_cons_self, Nat.eq_of_beq_eq_true hl, h⟩

theorem bit_posM {l : Nat} : ∀ {c : List Nat}, l ∈ c → l % 2 = 0 → (posM c).testBit (l / 2) = true
  | [], h, _ => by simp at h
  | a :: c, h, he => by
    change (cond (Nat.beq (a % 2) 0) (posM c ||| 2 ^ (a / 2)) (posM c)).testBit (l / 2) = true
    rcases List.mem_cons.1 h with rfl | h
    · have hb : Nat.beq (l % 2) 0 = true := by rw [he]; rfl
      rw [hb]
      simp
    · have ih := bit_posM h he
      cases Nat.beq (a % 2) 0 <;> simp [ih]

theorem bit_negM {l : Nat} : ∀ {c : List Nat}, l ∈ c → l % 2 = 1 → (negM c).testBit (l / 2) = true
  | [], h, _ => by simp at h
  | a :: c, h, he => by
    change (cond (Nat.beq (a % 2) 1) (negM c ||| 2 ^ (a / 2)) (negM c)).testBit (l / 2) = true
    rcases List.mem_cons.1 h with rfl | h
    · have hb : Nat.beq (l % 2) 1 = true := by rw [he]; rfl
      rw [hb]
      simp
    · have ih := bit_negM h he
      cases Nat.beq (a % 2) 1 <;> simp [ih]

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem single_eq {x : Nat} (h : single x = true) {v w : Nat}
    (hv : x.testBit v = true) (hw : x.testBit w = true) : v = w := by
  have hx : x = 2 ^ Nat.log2 x := Nat.eq_of_beq_eq_true h
  rw [hx, Nat.testBit_two_pow] at hv hw
  simp only [decide_eq_true_eq] at hv hw
  omega

theorem ne_zero_of_bit {x v : Nat} (h : x.testBit v = true) : Nat.beq x 0 = false := by
  cases hx : Nat.beq x 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true hx] at h; simp at h

theorem prop_sound (T : Tr) (i : Nat) (τ : Nat → Bool) (hT : ∀ h < i, SatL τ (get T h)) :
    ∀ (hs : List Nat) (tA fA : Nat), prop T i hs tA fA = true → Agr τ tA fA → False
  | [], _, _, h, _ => by simp [prop] at h
  | h :: hs, tA, fA, hp, hag => by
    change (and (Nat.blt h i) (stepB (posM (get T h)) (negM (get T h)) tA fA (prop T i hs)))
      = true at hp
    rw [Bool.and_eq_true] at hp
    obtain ⟨hlt, hp⟩ := hp
    have hhi : h < i := lt_of_blt hlt
    obtain ⟨l, hl, hsat⟩ := hT h hhi
    unfold stepB unitB at hp
    rcases hsat with ⟨he, hτ⟩ | ⟨ho, hτ⟩
    · -- positive literal `v = l / 2` true under τ: it survives in rp
      have hf : fA.testBit (l / 2) = false := by
        cases hb : fA.testBit (l / 2)
        · rfl
        · have := (hag (l / 2)).2 hb; rw [hτ] at this; exact absurd this (by decide)
      have hrp : (posM (get T h) ^^^ (posM (get T h) &&& fA)).testBit (l / 2) = true := by
        simp [Nat.testBit_xor, Nat.testBit_and, bit_posM hl he, hf]
      rw [ne_zero_of_bit hrp] at hp
      cases hrn : Nat.beq (negM (get T h) ^^^ (negM (get T h) &&& tA)) 0
      · rw [hrn] at hp; simp at hp
      · rw [hrn] at hp
        simp only [Bool.cond_true, Bool.false_or, Bool.and_eq_true] at hp
        refine prop_sound T i τ hT hs _ _ hp.2 (fun w => ⟨fun hw => ?_, (hag w).2⟩)
        rw [Nat.testBit_or, Bool.or_eq_true] at hw
        rcases hw with hw | hw
        · exact (hag w).1 hw
        · rw [← single_eq hp.1 hrp hw]; exact hτ
    · -- negative literal `v = l / 2` false under τ: it survives in rn
      have ht : tA.testBit (l / 2) = false := by
        cases hb : tA.testBit (l / 2)
        · rfl
        · have := (hag (l / 2)).1 hb; rw [hτ] at this; exact absurd this (by decide)
      have hrn : (negM (get T h) ^^^ (negM (get T h) &&& tA)).testBit (l / 2) = true := by
        simp [Nat.testBit_xor, Nat.testBit_and, bit_negM hl ho, ht]
      rw [ne_zero_of_bit hrn] at hp
      simp only [Bool.cond_false, Bool.and_eq_true] at hp
      obtain ⟨-, hs1, hp⟩ := hp
      refine prop_sound T i τ hT hs _ _ hp (fun w => ⟨(hag w).1, fun hw => ?_⟩)
      rw [Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact (hag w).2 hw
      · rw [← single_eq hs1 hrn hw]; exact hτ

theorem rup_sound (T : Tr) (i : Nat) (τ : Nat → Bool) (hT : ∀ h < i, SatL τ (get T h))
    (c hs : List Nat) (hr : rup T i c hs = true) : SatL τ c := by
  by_contra hn
  refine prop_sound T i τ hT hs _ _ hr (fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
  · obtain ⟨l, hl, ho, rfl⟩ := negM_bit v c hv
    cases hb : τ (l / 2)
    · exact absurd ⟨l, hl, Or.inr ⟨ho, hb⟩⟩ hn
    · rfl
  · obtain ⟨l, hl, he, rfl⟩ := posM_bit v c hv
    cases hb : τ (l / 2)
    · rfl
    · exact absurd ⟨l, hl, Or.inl ⟨he, hb⟩⟩ hn

theorem go_sound (T : Tr) (τ : Nat → Bool) : ∀ (steps : List (List Nat)) (i : Nat),
    go T steps i = true → (∀ h < i, SatL τ (get T h)) → ∀ h < i + steps.length, SatL τ (get T h)
  | [], i, _, hT, h, hh => hT h (by simpa using hh)
  | hs :: steps, i, hg, hT, h, hh => by
    change (and (rup T i (get T i) hs) (go T steps (i + 1))) = true at hg
    rw [Bool.and_eq_true] at hg
    have hi := rup_sound T i τ hT _ hs hg.1
    refine go_sound T τ steps (i + 1) hg.2 (fun h' hh' => ?_) h (by simp at hh ⊢; omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh' with h1 | rfl
    · exact hT h' h1
    · exact hi

theorem leq_eq : ∀ a b : List Nat, leq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h
  | x :: a, y :: b, h => by
    change (and (Nat.beq x y) (leq a b)) = true at h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, leq_eq a b h.2]

theorem agree_get (T : Tr) : ∀ (cnf : List (List Nat)) (i : Nat), agree T cnf i = true →
    ∀ j (hj : j < cnf.length), get T (i + j) = cnf[j]
  | [], _, _, j, hj => by simp at hj
  | c :: cnf, i, ha, j, hj => by
    change (and (leq (get T i) c) (agree T cnf (i + 1))) = true at ha
    rw [Bool.and_eq_true] at ha
    rcases j with _ | j
    · simpa using leq_eq _ _ ha.1
    · have := agree_get T cnf (i + 1) ha.2 j (by simpa using hj)
      rw [show i + (j + 1) = i + 1 + j by omega, this]; rfl

theorem unsat_of_check (T : Tr) (cnf steps : List (List Nat)) (k0 e : Nat)
    (h : check T cnf steps k0 e = true) : ¬ ∃ τ : Nat → Bool, ∀ c ∈ cnf, SatL τ c := by
  rintro ⟨τ, hτ⟩
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hk, ha, hg, he, hn⟩ := h
  have hk : k0 = cnf.length := Nat.eq_of_beq_eq_true hk
  have hT : ∀ j < k0, SatL τ (get T j) := by
    intro j hj
    have := agree_get T cnf 0 ha j (hk ▸ hj)
    rw [Nat.zero_add] at this
    rw [this]; exact hτ _ (List.getElem_mem _)
  have hs := go_sound T τ steps k0 hg hT e (lt_of_blt he)
  obtain ⟨l, hl, -⟩ := hs
  cases hc : get T e with
  | nil => rw [hc] at hl; simp at hl
  | cons a t => rw [hc] at hn; simp [isNil] at hn

end

end Rup
namespace Rup
-- x1, ¬x1 : codes 2, 3 ; lemma: empty clause from hints 0 1
def T0 : Tr := Tr.nd (Tr.nd Tr.lf [3] Tr.lf) [2] (Tr.nd Tr.lf [] Tr.lf)
theorem t0 : check T0 [[2], [3]] [[0, 1]] 2 2 = true := by decide +kernel
theorem u0 : ¬ ∃ τ : Nat → Bool, ∀ c ∈ [[2], [3]], SatL τ c := unsat_of_check _ _ _ _ _ t0
#print axioms u0
end Rup

import Mathlib

/-!
# rup: kernel-checked RUP (LRAT without RAT) checker on Nat bitmasks (generic part, v5)

A clause is a pair of variable lists `(P, N)`: satisfied by `τ` when some `v ∈ P` has `τ v = true`
or some `v ∈ N` has `τ v = false` (`SatC`).  In the data each list is packed into one Nat (the
variables, all `≥ 1`, are its base-`B` digits; digit `0` ends the list); a hint list is packed the
same way in base `B2` with digits `index + 1`.  All clauses (CNF first, then the proof's lemmas)
sit in one binary tree `Tr` (Braun indexing, `O(log m)` lookup); node `i` holds clause `i` and, for
a lemma, its hints.

A RUP step for clause `i` starts from the assignment falsifying it (masks `tA` = variables true,
`fA` = variables false); for each hint `h < i` the hint clause's literals not yet falsified
(`rp`, `rn`) must be empty (conflict: step ok) or one bit (unit: assign it); else the step fails.
Kernel cost notes (measured, README): only `Nat.land / lor / xor / beq / ble / pow / div / mod / sub`
(GMP) in hot code, explicit recursors, `Bool.rec` instead of `cond / and / or`; the hint index is
the recursor's predecessor of the digit (a literal), so equal hints in different steps give equal
`get T h` terms and the kernel's whnf cache decodes each hint clause once per declaration.
`Nat.log2` is NOT kernel-accelerated (never use it here).

`unsat_of_check`: `check … = true` ⇒ no assignment satisfies clauses `0 … k0-1`.
`unsat_of_check_gen`: the same for any clause function `f` the kernel checks equal to them.
-/

namespace Rup

noncomputable section

inductive Tr where
  | lf : Tr
  | nd : Tr → Nat → Nat → Nat → Tr → Tr

/-- Braun lookup: index 0 at the root, odd `i` → left child `i / 2`, even `i > 0` → right `i / 2 - 1`.
Result: (packed positive variables, packed negative variables, packed hints). -/
def get : Tr → Nat → Nat × Nat × Nat :=
  @Tr.rec (fun _ => Nat → Nat × Nat × Nat) (fun _ => (nat_lit 0, nat_lit 0, nat_lit 0))
    (fun _ cp cn hs _ ihl ihr i =>
      @Bool.rec (fun _ => Nat × Nat × Nat)
        (@Bool.rec (fun _ => Nat × Nat × Nat) (ihr (Nat.sub (Nat.div i (nat_lit 2)) (nat_lit 1)))
          (ihl (Nat.div i (nat_lit 2))) (Nat.beq (Nat.mod i (nat_lit 2)) (nat_lit 1)))
        (cp, cn, hs) (Nat.beq i (nat_lit 0)))

/-- base-`B` digits of `x`, at most `n` of them, stopping at `x = 0` -/
def dec (B : Nat) : Nat → Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih x => @Bool.rec (fun _ => List Nat) (Nat.mod x B :: ih (Nat.div x B)) [] (Nat.beq x (nat_lit 0)))

def mkL : List Nat → Nat :=
  @List.rec Nat (fun _ => Nat) (nat_lit 0) (fun v _ ih => Nat.lor (Nat.pow (nat_lit 2) v) ih)

/-- mask of the packed variable list `x` (= `mkL (dec B n x)`, no intermediate list) -/
def mk (B : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => nat_lit 0)
    (fun _ ih x => @Bool.rec (fun _ => Nat)
      (Nat.lor (Nat.pow (nat_lit 2) (Nat.mod x B)) (ih (Nat.div x B))) (nat_lit 0) (Nat.beq x (nat_lit 0)))

def single (x : Nat) : Bool := Nat.beq (Nat.land x (Nat.sub x (nat_lit 1))) (nat_lit 0)

/-- one hint, given its not-yet-falsified positive / negative masks `rp`, `rn`:
`cond (rn == 0) (rp == 0 || (single rp && k (tA ||| rp) fA)) (rp == 0 && (single rn && k tA (fA ||| rn)))` -/
def unit (rp rn tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool) false
      (@Bool.rec (fun _ => Bool) false (k tA (Nat.lor fA rn)) (single rn)) (Nat.beq rp (nat_lit 0)))
    (@Bool.rec (fun _ => Bool)
      (@Bool.rec (fun _ => Bool) false (k (Nat.lor tA rp) fA) (single rp)) true (Nat.beq rp (nat_lit 0)))
    (Nat.beq rn (nat_lit 0))

def stepH (p n tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  unit (Nat.xor p (Nat.land p fA)) (Nat.xor n (Nat.land n tA)) tA fA k

def hint (T : Tr) (B F i h tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (stepH (mk B F (get T h).1) (mk B F (get T h).2.1) tA fA k) (Nat.blt h i)

/-- unit propagation over the packed hint list `x` (fuel `n`); the digit `d = x % B2` is `0` at the
end, else `h + 1` and the recursor hands over `h` itself -/
def prop (T : Tr) (B F B2 i : Nat) : Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false)
    (fun _ ih x tA fA => @Nat.rec (fun _ => Bool) false
      (fun h _ => hint T B F i h tA fA (ih (Nat.div x B2))) (Nat.mod x B2))

def rup (T : Tr) (B F B2 Fh i : Nat) (c : Nat × Nat × Nat) : Bool :=
  prop T B F B2 i Fh c.2.2 (mk B F c.2.1) (mk B F c.1)

def go (T : Tr) (B F B2 Fh : Nat) : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih i => @Bool.rec (fun _ => Bool) false (ih (Nat.add i (nat_lit 1))) (rup T B F B2 Fh i (get T i)))

/-- `B, F`: variable base and max list length; `B2, Fh`: hint base and max hint count;
`k0` CNF clauses, `n` lemmas, `e` the index of an empty clause -/
def check (T : Tr) (B F B2 Fh k0 n e : Nat) : Bool :=
  and (go T B F B2 Fh n k0) (and (Nat.blt e (Nat.add k0 n))
    (and (Nat.beq (get T e).1 (nat_lit 0)) (Nat.beq (get T e).2.1 (nat_lit 0))))

def leq : List Nat → List Nat → Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun b => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) b)
    (fun a _ ih b => @List.rec Nat (fun _ => Bool) false (fun x t _ => and (Nat.beq a x) (ih t)) b)

/-- clause `j` of the tree -/
def cl (T : Tr) (B F j : Nat) : List Nat × List Nat := (dec B F (get T j).1, dec B F (get T j).2.1)

/-- the CNF clauses in the tree are `f 0, …, f (k0-1)` -/
def agree (T : Tr) (B F : Nat) (f : Nat → List Nat × List Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun j ih => and (and (leq (dec B F (get T j).1) (f j).1) (leq (dec B F (get T j).2.1) (f j).2)) ih)

/-! ### semantics and soundness -/

/-- clause `(P, N)` is satisfied by `τ` -/
def SatC (τ : Nat → Bool) (c : List Nat × List Nat) : Prop :=
  (∃ v ∈ c.1, τ v = true) ∨ (∃ v ∈ c.2, τ v = false)

/-- the partial assignment `(tA, fA)` agrees with `τ` -/
def Agr (τ : Nat → Bool) (tA fA : Nat) : Prop :=
  ∀ v, (tA.testBit v = true → τ v = true) ∧ (fA.testBit v = true → τ v = false)

theorem mk_eq (B : Nat) : ∀ n x, mk B n x = mkL (dec B n x)
  | 0, _ => rfl
  | n + 1, x => by
    change @Bool.rec (fun _ => Nat) (Nat.lor (Nat.pow 2 (Nat.mod x B)) (mk B n (Nat.div x B))) 0
        (Nat.beq x 0) =
      mkL (@Bool.rec (fun _ => List Nat) (Nat.mod x B :: dec B n (Nat.div x B)) [] (Nat.beq x 0))
    cases Nat.beq x 0
    · change Nat.lor (Nat.pow 2 (Nat.mod x B)) (mk B n (Nat.div x B)) =
        Nat.lor (Nat.pow 2 (Nat.mod x B)) (mkL (dec B n (Nat.div x B)))
      rw [mk_eq B n]
    · rfl

theorem mkL_bit (v : Nat) : ∀ l : List Nat, (mkL l).testBit v = true ↔ v ∈ l
  | [] => by simp [mkL]
  | a :: l => by
    change (2 ^ a ||| mkL l).testBit v = true ↔ v ∈ a :: l
    rw [Nat.testBit_or, Bool.or_eq_true, mkL_bit v l, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem mk_bit (B n x v : Nat) : (mk B n x).testBit v = true ↔ v ∈ dec B n x := by
  rw [mk_eq]; exact mkL_bit v _

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

theorem single_eq {x : Nat} (h : single x = true) {v w : Nat}
    (hv : x.testBit v = true) (hw : x.testBit w = true) : v = w := by
  have h0 : x &&& (x - 1) = 0 := Nat.eq_of_beq_eq_true h
  have hx : x ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨k, rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hx).1 h0
  rw [Nat.testBit_two_pow] at hv hw
  simp only [decide_eq_true_eq] at hv hw
  omega

theorem ne_zero_of_bit {x v : Nat} (h : x.testBit v = true) : Nat.beq x 0 = false := by
  cases hx : Nat.beq x 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true hx] at h; simp at h

theorem unit_eq (rp rn tA fA : Nat) (k : Nat → Nat → Bool) : unit rp rn tA fA k =
    cond (Nat.beq rn 0) (Nat.beq rp 0 || (single rp && k (tA ||| rp) fA))
      (Nat.beq rp 0 && (single rn && k tA (fA ||| rn))) := by
  unfold unit
  cases Nat.beq rn 0 <;> cases Nat.beq rp 0 <;> cases single rp <;> cases single rn <;> rfl

theorem hint_eq (T : Tr) (B F i h tA fA : Nat) (k : Nat → Nat → Bool) : hint T B F i h tA fA k =
    (Nat.blt h i && stepH (mk B F (get T h).1) (mk B F (get T h).2.1) tA fA k) := by
  unfold hint
  cases Nat.blt h i <;> rfl

theorem prop_sound (T : Tr) (B F B2 i : Nat) (τ : Nat → Bool)
    (hT : ∀ h < i, SatC τ (cl T B F h)) :
    ∀ (n x tA fA : Nat), prop T B F B2 i n x tA fA = true → Agr τ tA fA → False
  | 0, _, _, _, hp, _ => Bool.false_ne_true hp
  | n + 1, x, tA, fA, hp, hag => by
    change @Nat.rec (fun _ => Bool) false
      (fun h _ => hint T B F i h tA fA (prop T B F B2 i n (Nat.div x B2))) (Nat.mod x B2) = true at hp
    generalize Nat.mod x B2 = d at hp
    cases d with
    | zero => exact Bool.false_ne_true hp
    | succ h =>
      change hint T B F i h tA fA (prop T B F B2 i n (Nat.div x B2)) = true at hp
      rw [hint_eq, Bool.and_eq_true] at hp
      obtain ⟨hlt, hp⟩ := hp
      unfold stepH at hp
      rw [unit_eq] at hp
      have hsat := hT h (lt_of_blt hlt)
      generalize hP : mk B F (get T h).1 = P at hp
      generalize hN : mk B F (get T h).2.1 = N at hp
      rcases hsat with ⟨v, hv, hτ⟩ | ⟨v, hv, hτ⟩
      · -- positive literal `v` true under τ: it survives in rp
        have hPv : P.testBit v = true := by rw [← hP, mk_bit]; exact hv
        have hf : fA.testBit v = false := by
          cases hb : fA.testBit v
          · rfl
          · have := (hag v).2 hb; rw [hτ] at this; exact absurd this (by decide)
        have hrp : (P ^^^ (P &&& fA)).testBit v = true := by
          simp [Nat.testBit_xor, Nat.testBit_and, hPv, hf]
        change cond (Nat.beq (N ^^^ (N &&& tA)) 0)
          (Nat.beq (P ^^^ (P &&& fA)) 0 || (single (P ^^^ (P &&& fA)) &&
            prop T B F B2 i n (Nat.div x B2) (tA ||| (P ^^^ (P &&& fA))) fA))
          (Nat.beq (P ^^^ (P &&& fA)) 0 && (single (N ^^^ (N &&& tA)) &&
            prop T B F B2 i n (Nat.div x B2) tA (fA ||| (N ^^^ (N &&& tA))))) = true at hp
        rw [ne_zero_of_bit hrp] at hp
        cases hrn : Nat.beq (N ^^^ (N &&& tA)) 0
        · rw [hrn] at hp; simp at hp
        · rw [hrn] at hp
          simp only [Bool.cond_true, Bool.false_or, Bool.and_eq_true] at hp
          refine prop_sound T B F B2 i τ hT n _ _ _ hp.2 (fun w => ⟨fun hw => ?_, (hag w).2⟩)
          rw [Nat.testBit_or, Bool.or_eq_true] at hw
          rcases hw with hw | hw
          · exact (hag w).1 hw
          · rw [← single_eq hp.1 hrp hw]; exact hτ
      · -- negative literal `v` false under τ: it survives in rn
        have hNv : N.testBit v = true := by rw [← hN, mk_bit]; exact hv
        have ht : tA.testBit v = false := by
          cases hb : tA.testBit v
          · rfl
          · have := (hag v).1 hb; rw [hτ] at this; exact absurd this (by decide)
        have hrn : (N ^^^ (N &&& tA)).testBit v = true := by
          simp [Nat.testBit_xor, Nat.testBit_and, hNv, ht]
        change cond (Nat.beq (N ^^^ (N &&& tA)) 0)
          (Nat.beq (P ^^^ (P &&& fA)) 0 || (single (P ^^^ (P &&& fA)) &&
            prop T B F B2 i n (Nat.div x B2) (tA ||| (P ^^^ (P &&& fA))) fA))
          (Nat.beq (P ^^^ (P &&& fA)) 0 && (single (N ^^^ (N &&& tA)) &&
            prop T B F B2 i n (Nat.div x B2) tA (fA ||| (N ^^^ (N &&& tA))))) = true at hp
        rw [ne_zero_of_bit hrn] at hp
        simp only [Bool.cond_false, Bool.and_eq_true] at hp
        obtain ⟨-, hs1, hp⟩ := hp
        refine prop_sound T B F B2 i τ hT n _ _ _ hp (fun w => ⟨(hag w).1, fun hw => ?_⟩)
        rw [Nat.testBit_or, Bool.or_eq_true] at hw
        rcases hw with hw | hw
        · exact (hag w).2 hw
        · rw [← single_eq hs1 hrn hw]; exact hτ

theorem rup_sound (T : Tr) (B F B2 Fh i : Nat) (τ : Nat → Bool)
    (hT : ∀ h < i, SatC τ (cl T B F h)) (hr : rup T B F B2 Fh i (get T i) = true) :
    SatC τ (cl T B F i) := by
  by_contra hn
  unfold SatC cl at hn
  refine prop_sound T B F B2 i τ hT Fh _ _ _ hr (fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
  · rw [mk_bit] at hv
    cases hb : τ v
    · exact absurd (Or.inr ⟨v, hv, hb⟩) hn
    · rfl
  · rw [mk_bit] at hv
    cases hb : τ v
    · rfl
    · exact absurd (Or.inl ⟨v, hv, hb⟩) hn

theorem go_succ (T : Tr) (B F B2 Fh n i : Nat) : go T B F B2 Fh (n + 1) i =
    (rup T B F B2 Fh i (get T i) && go T B F B2 Fh n (i + 1)) := by
  change @Bool.rec (fun _ => Bool) false (go T B F B2 Fh n (Nat.add i 1)) (rup T B F B2 Fh i (get T i)) = _
  cases rup T B F B2 Fh i (get T i) <;> rfl

theorem go_sound (T : Tr) (B F B2 Fh : Nat) (τ : Nat → Bool) : ∀ (n i : Nat),
    go T B F B2 Fh n i = true → (∀ h < i, SatC τ (cl T B F h)) →
      ∀ h < i + n, SatC τ (cl T B F h)
  | 0, i, _, hT, h, hh => hT h (by simpa using hh)
  | n + 1, i, hg, hT, h, hh => by
    rw [go_succ, Bool.and_eq_true] at hg
    have hi := rup_sound T B F B2 Fh i τ hT hg.1
    refine go_sound T B F B2 Fh τ n (i + 1) hg.2 (fun h' hh' => ?_) h (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh' with h1 | rfl
    · exact hT h' h1
    · exact hi

theorem unsat_of_check (T : Tr) (B F B2 Fh k0 n e : Nat) (h : check T B F B2 Fh k0 n e = true) :
    ¬ ∃ τ : Nat → Bool, ∀ i < k0, SatC τ (cl T B F i) := by
  rintro ⟨τ, hτ⟩
  unfold check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hg, he, hp, hn⟩ := h
  have hs := go_sound T B F B2 Fh τ n k0 hg hτ e (lt_of_blt he)
  have h0 : (get T e).1 = 0 := Nat.eq_of_beq_eq_true hp
  have h1 : (get T e).2.1 = 0 := Nat.eq_of_beq_eq_true hn
  unfold SatC cl at hs
  rw [h0, h1] at hs
  cases F with
  | zero => rcases hs with ⟨v, hv, -⟩ | ⟨v, hv, -⟩ <;> exact absurd hv (by simp [dec])
  | succ F => rcases hs with ⟨v, hv, -⟩ | ⟨v, hv, -⟩ <;> exact absurd hv (by simp [dec])

theorem leq_eq : ∀ a b : List Nat, leq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h
  | x :: a, y :: b, h => by
    change (and (Nat.beq x y) (leq a b)) = true at h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, leq_eq a b h.2]

theorem agree_eq (T : Tr) (B F : Nat) (f : Nat → List Nat × List Nat) :
    ∀ k, agree T B F f k = true → ∀ j < k, cl T B F j = f j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    change (and (and (leq (dec B F (get T k).1) (f k).1) (leq (dec B F (get T k).2.1) (f k).2))
      (agree T B F f k)) = true at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
    · exact agree_eq T B F f k h.2 j h1
    · unfold cl; rw [leq_eq _ _ h.1.1, leq_eq _ _ h.1.2]

/-- the user-facing form: any clause function `f` the kernel checks against the tree -/
theorem unsat_of_check_gen (T : Tr) (B F B2 Fh k0 n e : Nat) (f : Nat → List Nat × List Nat)
    (h : and (agree T B F f k0) (check T B F B2 Fh k0 n e) = true) :
    ¬ ∃ τ : Nat → Bool, ∀ i < k0, SatC τ (f i) := by
  rw [Bool.and_eq_true] at h
  rintro ⟨τ, hτ⟩
  exact unsat_of_check T B F B2 Fh k0 n e h.2
    ⟨τ, fun i hi => (agree_eq T B F f k0 h.1 i hi) ▸ hτ i hi⟩

/-! ### splitting the kernel check into pieces (bounded kernel memory per declaration) -/

theorem go_join (T : Tr) (B F B2 Fh : Nat) : ∀ (b a n i j : Nat), a + b = n → i + b = j →
    go T B F B2 Fh b i = true → go T B F B2 Fh a j = true → go T B F B2 Fh n i = true
  | 0, a, n, i, j, hn, hj, _, h2 => by
    rw [Nat.add_zero] at hn hj; subst hn; subst hj; exact h2
  | b + 1, a, n, i, j, hn, hj, h1, h2 => by
    subst hn
    rw [go_succ, Bool.and_eq_true] at h1
    rw [show a + (b + 1) = (a + b) + 1 by omega, go_succ, h1.1,
      go_join T B F B2 Fh b a (a + b) (i + 1) j rfl (by omega) h1.2 h2]
    rfl

theorem check_of (T : Tr) (B F B2 Fh k0 n e : Nat) (h1 : go T B F B2 Fh n k0 = true)
    (h2 : and (Nat.blt e (Nat.add k0 n))
      (and (Nat.beq (get T e).1 (nat_lit 0)) (Nat.beq (get T e).2.1 (nat_lit 0))) = true) :
    check T B F B2 Fh k0 n e = true := by
  unfold check; rw [h1, h2]; rfl

end

end Rup

/-! ## instance php6_5g: 30 vars, 81 clauses, 141 RUP steps, 1911 hints, 5220 hint literals -/

namespace Rup

noncomputable def T : Tr :=
  (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 20522148 715 2763267210558829201198096 Tr.lf) 0 787 0 (Tr.nd Tr.lf 0 28229 14521318747135001543949756 Tr.lf)) 0 716 0 (Tr.nd (Tr.nd Tr.lf 24 14 6099562865547642966059468947916706230409321 Tr.lf) 3 971 1705709920687831371455753486357855 Tr.lf)) 0 523 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 942664 14 136858510763000533447624590806005217867041129 Tr.lf) 0 980 0 (Tr.nd Tr.lf 877 1 44138449883635922336040102116815 Tr.lf)) 0 909 0 (Tr.nd (Tr.nd Tr.lf 984162243681 0 7432481868828203947517652585 Tr.lf) 786 390 1539100294815421056267922859448729450304138345 Tr.lf))) 0 353 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 20935 52024475694861338615938010339679849 Tr.lf) 0 490 0 (Tr.nd Tr.lf 641 13 406124830533588301877904863577019 Tr.lf)) 0 739 0 (Tr.nd (Tr.nd Tr.lf 776 21 3335210510649936413688086602396385919533190259561 Tr.lf) 0 971 2695309866818538226054703233895 Tr.lf)) 0 546 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 28 659130485398765927495302 Tr.lf) 742630 974 12390406167284561 (Tr.nd Tr.lf 0 7 13326538829438858485419451 Tr.lf)) 0 932 0 (Tr.nd (Tr.nd Tr.lf 24 723 3751087919083922914225144208066457707625 Tr.lf) 0 30507 49191842945990150107749592323385084495 Tr.lf)))) 21613104 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 715 15320693586963911563886577018888375337577 Tr.lf) 0 485 0 (Tr.nd Tr.lf 650 12 913184444349413727995977273228995 Tr.lf)) 0 886 0 (Tr.nd (Tr.nd Tr.lf 773 30375 394695940687408853914785951083870273 Tr.lf) 0 31494 9598885415534011515765210688 Tr.lf)) 0 848 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 29158 327500448543737842609814785101 Tr.lf) 809255 971 12390405409360721 (Tr.nd Tr.lf 13 0 1371517058152023886094043059202281148 Tr.lf)) 0 292 0 (Tr.nd (Tr.nd Tr.lf 24833 0 59995089924039553715869291579790931173553 Tr.lf) 968105058 21 316435536848105063189097 Tr.lf))) 0 358 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 29966599 450 2490034182289839301148521 Tr.lf) 0 655 0 (Tr.nd Tr.lf 20 0 105245293658338467655757456111119691305109092810435 Tr.lf)) 0 744 0 (Tr.nd (Tr.nd Tr.lf 1015556098692193 0 24206926124500627727166313 Tr.lf) 24 524 234202533673328967725877375814027470449391182185 Tr.lf)) 0 551 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 28835 718 794323638830841705 Tr.lf) 419 31399 977893919946196257297 (Tr.nd Tr.lf 2 0 7445796314 Tr.lf)) 0 937 0 (Tr.nd (Tr.nd Tr.lf 0 9 15290 Tr.lf) 0 811 17697347338711366361729888753787532481129 Tr.lf))))) 10789094 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 773 11 30246779311465862902845820 Tr.lf) 0 952 0 (Tr.nd Tr.lf 0 578 95720034981017363996551487401202837951 Tr.lf)) 0 721 0 (Tr.nd (Tr.nd Tr.lf 30034248 22 15734966715049205504810345 Tr.lf) 3 961 42412137911545650630016169280164260738953279131233 Tr.lf)) 0 843 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 784 29126 653148840677212054238525 Tr.lf) 0 1000865 71350275481777297493722890 (Tr.nd Tr.lf 13 6 246867563948785613 Tr.lf)) 0 914 0 (Tr.nd (Tr.nd Tr.lf 29118721 0 1917870459511672785442217806056076451554316204021690729 Tr.lf) 786 394 1137862394925947123983737207502108685501361257 Tr.lf))) 0 673 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 864720001 28 107458147113 Tr.lf) 0 810 0 (Tr.nd Tr.lf 28289 0 6897355393254126385146542684194204726693535342764211907 Tr.lf)) 0 424 0 (Tr.nd (Tr.nd Tr.lf 29256 481 2219629216351421886971526007913 Tr.lf) 0 24076 89068685364744443407491998324773164137 Tr.lf)) 0 866 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 14597 109160335500764868910189038136929385 Tr.lf) 419 31494 424491581177810794302 (Tr.nd Tr.lf 0 1 2009 Tr.lf)) 0 617 0 (Tr.nd (Tr.nd Tr.lf 24 0 38591652235810957983916551046810379725612159092320994154935913 Tr.lf) 18 25956 233775222413859337871879947001231465 Tr.lf)))) 32437114 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 11 40944932092563168690474319187797070364580758162537 Tr.lf) 0 805 0 (Tr.nd Tr.lf 916 7 369368386045707534019 Tr.lf)) 0 419 0 (Tr.nd (Tr.nd Tr.lf 776 692 6560949951138116058560427284184174349350643049 Tr.lf) 24 967 81103739288145333546845413775950424163 Tr.lf)) 0 226 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 29161 52024470413055244723066639806123085 Tr.lf) 0 999844 35082500893338421999907895 (Tr.nd Tr.lf 0 8 10964 Tr.lf)) 0 612 0 (Tr.nd (Tr.nd Tr.lf 776 17 422577006599220760048123134612159143240640542057 Tr.lf) 24 12 87724397746588575241596257689183894224085033097065 Tr.lf))) 0 678 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 30170696 14 27945045888195825393475173437055666537 Tr.lf) 0 975 0 (Tr.nd Tr.lf 0 10 18892 Tr.lf)) 0 589 0 (Tr.nd (Tr.nd Tr.lf 31493191832673 0 173 Tr.lf) 592 812 245831271189218351938058792066931629146186089 Tr.lf)) 0 871 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24805 14 580342409134566128321737553293076296180997481 Tr.lf) 3 31305 41599319029098522928525941321453917 (Tr.nd Tr.lf 0 0 1760732 Tr.lf)) 0 782 0 (Tr.nd (Tr.nd Tr.lf 0 19 16570 Tr.lf) 25157 875 6360560942380981883043980406216239499710844 Tr.lf)))))) 5377089 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 25157 11 1628303561216922582756171926375723565705871743 Tr.lf) 0 947 0 (Tr.nd Tr.lf 0 882 95720033787902566049260633223524629691 Tr.lf)) 0 876 0 (Tr.nd (Tr.nd Tr.lf 674120 854 16329955622198562 Tr.lf) 3 972 251307275278947564362668932407228892909977752927 Tr.lf)) 0 683 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 772 29222 1291632692092000732942 Tr.lf) 0 985 0 (Tr.nd Tr.lf 877 7 123133257064568987115068576484795 Tr.lf)) 0 754 0 (Tr.nd (Tr.nd Tr.lf 776 15 54675068116479341891651086505 Tr.lf) 30520 387 1514903998981742953 Tr.lf))) 0 513 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 786 455 1561488133612804583221823427505846327273406313 Tr.lf) 0 650 0 (Tr.nd Tr.lf 898209 16 24504328955127445726340031331173807122879 Tr.lf)) 0 899 0 (Tr.nd (Tr.nd Tr.lf 776 18 1471771169464429776975385905956190817968029007204428523625 Tr.lf) 0 30 1656840328232556631624492198747688854966350 Tr.lf)) 0 706 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 526 23826417912142002210175370149866218274665 Tr.lf) 3 976 336942149478287233403500256678830171494502059601 (Tr.nd Tr.lf 6 0 12192632536 Tr.lf)) 0 457 0 (Tr.nd (Tr.nd Tr.lf 24 22 20960862638391100915748301957366135028178234280425321 Tr.lf) 18 25955 301234516758031849185586633625270377 Tr.lf)))) 27025109 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 690497798 27 249175352094 Tr.lf) 0 645 0 (Tr.nd Tr.lf 650 11 913184462554135434355931678031555 Tr.lf)) 0 259 0 (Tr.nd (Tr.nd Tr.lf 776 949 137105084296368808249126279050331193206393933331 Tr.lf) 9 984 21288480193969141169931980766370473827 Tr.lf)) 0 853 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 772 29199 593024861261 Tr.lf) 3 977 80037564791214376069536060995696396197385948753 (Tr.nd Tr.lf 0 3 9940 Tr.lf)) 0 452 0 (Tr.nd (Tr.nd Tr.lf 776 27 177199016197014904112243585762971814324 Tr.lf) 30255367 4 16518481458281 Tr.lf))) 0 518 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 30170704 454 95528827972878019149512553 Tr.lf) 0 815 0 (Tr.nd Tr.lf 0 5 17868 Tr.lf)) 0 904 0 (Tr.nd (Tr.nd Tr.lf 31493191832673 0 57183213329068 Tr.lf) 29860 390 2956051369470402921 Tr.lf)) 0 711 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 456 62932802004346036339746059214289367930968709481 Tr.lf) 3 31410 119483771906795350230792055477381934 (Tr.nd Tr.lf 27 0 28988369371 Tr.lf)) 0 622 0 (Tr.nd (Tr.nd Tr.lf 0 14 16058 Tr.lf) 952 587 664516594778976189545 Tr.lf))))) 16201099 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 775 587 16891235219030914 Tr.lf) 0 325 0 (Tr.nd Tr.lf 0 18 39477721728173946214579670485763064735024746817983 Tr.lf)) 0 881 0 (Tr.nd (Tr.nd Tr.lf 776 5 686941969822264264516021181429168805793232253192362303593 Tr.lf) 3 30 88002224886396823549909626517508361489550552125861698359377 Tr.lf)) 0 688 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 784 910 223443399015785950074885864374547312590795315 Tr.lf) 0 31265 58512038793438915490013004557929160482 (Tr.nd Tr.lf 877 0 68478091218278647763735116290009914582748860 Tr.lf)) 0 919 0 (Tr.nd (Tr.nd Tr.lf 909569 0 10192516413909862903221681265558286237081777 Tr.lf) 786 12 1251092934030122068596666264930521193616378767402120342633 Tr.lf))) 0 833 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 24839 526 3486194365783558067730272292548278367108969 Tr.lf) 0 970 0 (Tr.nd Tr.lf 641 0 411114417421473932018427959170032762649409668027 Tr.lf)) 0 584 0 (Tr.nd (Tr.nd Tr.lf 30992307297 7 369368414742923449961 Tr.lf) 26785 392 4036915409391657321 Tr.lf)) 0 391 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 28835 686 1875187484723593065 Tr.lf) 3 31506 41599309707954832935863109817346862 (Tr.nd Tr.lf 0 26 4057 Tr.lf)) 0 777 0 (Tr.nd (Tr.nd Tr.lf 0 4 14266 Tr.lf) 18 811 12426569635312200932540857522748476247495374953 Tr.lf)))) 0 193 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 772 27271 738230355530908255567 Tr.lf) 0 965 0 (Tr.nd Tr.lf 20 5 199948835020699166214050019313854221723382299837 Tr.lf)) 0 579 0 (Tr.nd (Tr.nd Tr.lf 25160 21 14218967767078530802675332144292598959205115608016489 Tr.lf) 9 30 89174505715217445478467298417795457672121170733155 Tr.lf)) 0 386 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 24 911 308374798196251191916454053025592337237749346867 Tr.lf) 0 31236 58512036407309509490267197591035645971 (Tr.nd Tr.lf 0 28 12500 Tr.lf)) 0 772 0 (Tr.nd (Tr.nd Tr.lf 776 0 182158771195551254782784257517472873772865554841018830463081 Tr.lf) 0 976459 26605834320694571378030652 Tr.lf))) 0 838 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 29966599 449 5002333150596974912552809 Tr.lf) 0 820 0 (Tr.nd Tr.lf 0 15 19660 Tr.lf)) 0 749 0 (Tr.nd (Tr.nd Tr.lf 690492513 27 231995417370 Tr.lf) 786 392 5655811273716385150564377908885744745 Tr.lf)) 0 556 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 775 14 47883464234214176164750348235461664105 Tr.lf) 3 978 302643504294250311120310179105828140181514571345 Tr.lf) 0 942 0 (Tr.nd (Tr.nd Tr.lf 0 29 17082 Tr.lf) 30469 11 6993510715325758518028893842002343245363330576628743273 Tr.lf)))))))

theorem p0 : go T 32 10 256 26 141 81 = true := by decide +kernel

theorem g0 : go T 32 10 256 26 141 81 = true := p0

theorem fin : and (Nat.blt 221 (Nat.add 81 141)) (and (Nat.beq (get T 221).1 (nat_lit 0)) (Nat.beq (get T 221).2.1 (nat_lit 0))) = true := by
  decide +kernel

theorem chk : check T 32 10 256 26 81 141 221 = true := check_of T 32 10 256 26 81 141 221 g0 fin

/-- PHP(P, H) as clauses `(positive variables, negative variables)` (variable `p * H + h + 1` =
pigeon `p` in hole `h`), in the order of `gen_php.py`: one "pigeon in some hole" clause per pigeon,
then for every hole `h` and pigeons `p < q` the clause `¬x(p,h) ∨ ¬x(q,h)`. -/
def phpCnf (P H : Nat) : List (List Nat × List Nat) :=
  (List.range P).map (fun p => ((List.range H).map (fun h => p * H + h + 1), [])) ++
  (List.range H).flatMap (fun h => (List.range P).flatMap (fun p =>
    ((List.range P).filter (fun q => p < q)).map (fun q => ([], [p * H + h + 1, q * H + h + 1]))))

theorem agr : agree T 32 10 (fun i => (phpCnf 6 5).getD i ([], [])) 81 = true := by decide +kernel

/-- the user-facing statement: no assignment satisfies `phpCnf 6 5` -/
theorem unsat_gen : ¬ ∃ τ : Nat → Bool, ∀ i < 81, SatC τ ((phpCnf 6 5).getD i ([], [])) :=
  unsat_of_check_gen T 32 10 256 26 81 141 221 (fun i => (phpCnf 6 5).getD i ([], [])) (by simp only [agr, chk, Bool.and_self])

#print axioms unsat_gen

theorem unsat : ¬ ∃ τ : Nat → Bool, ∀ i < 81, SatC τ (cl T 32 10 i) :=
  unsat_of_check T 32 10 256 26 81 141 221 chk

#print axioms unsat

end Rup

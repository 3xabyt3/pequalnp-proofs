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

/-! ## instance php5_4: 20 vars, 45 clauses, 40 RUP steps, 339 hints, 808 hint literals -/

namespace Rup

set_option maxHeartbeats 100000000 in
noncomputable def T : Tr :=
  (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 3 11 348776418552633378717864115 Tr.lf) 0 615 0 Tr.lf) 0 194 0 (Tr.nd (Tr.nd Tr.lf 18 0 11330639 Tr.lf) 0 20899 1442850461492905357 Tr.lf)) 0 417 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 0 19 3780 Tr.lf) 0 392 0 Tr.lf) 0 586 0 (Tr.nd Tr.lf 17669 2 1100858312755 Tr.lf))) 540109 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 3 0 161124115639987326050783520388816182 Tr.lf) 0 260 0 Tr.lf) 0 326 0 (Tr.nd (Tr.nd Tr.lf 9 0 7448402 Tr.lf) 3 325 646134465573900769414195 Tr.lf)) 0 549 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 16 0 271558736250006862551638855 Tr.lf) 0 652 0 Tr.lf) 0 483 0 (Tr.nd Tr.lf 520 11 17755291878664167772467 Tr.lf)))) 269509 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 18 386 1819312673756674846758323 Tr.lf) 0 619 0 Tr.lf) 0 450 0 (Tr.nd (Tr.nd Tr.lf 0 10 3152 Tr.lf) 0 649 309788514628133706783217585 Tr.lf)) 0 293 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 520 0 26019285123940397933255 Tr.lf) 0 648 0 Tr.lf) 0 227 0 (Tr.nd Tr.lf 3 9 1258782484688094216308621341524915 Tr.lf))) 0 161 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 0 11 3524 Tr.lf) 0 516 0 Tr.lf) 0 582 0 (Tr.nd Tr.lf 3 10 1421363314322021688900011386276019 Tr.lf)) 0 553 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 0 12 5580 Tr.lf) 0 20929 2163425709308709527 Tr.lf) 0 359 0 (Tr.nd Tr.lf 259 11 2877111871140098740818227 Tr.lf))))) 134209 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 8 418 919435 Tr.lf) 0 491 0 Tr.lf) 0 322 0 (Tr.nd (Tr.nd Tr.lf 0 6 2896 Tr.lf) 0 653 580740259731639561592886572 Tr.lf)) 0 545 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 8 14 6777465149200837 Tr.lf) 0 520 0 Tr.lf) 0 590 0 (Tr.nd Tr.lf 537861 19 5645570464 Tr.lf))) 675409 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 0 7 3396 Tr.lf) 0 388 0 Tr.lf) 0 454 0 (Tr.nd (Tr.nd Tr.lf 0 0 174675 Tr.lf) 3 327 5747130318977953331268659 Tr.lf)) 0 425 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 0 8 5324 Tr.lf) 0 656 0 Tr.lf) 0 611 0 (Tr.nd Tr.lf 19587 6 310582282291 Tr.lf)))) 404809 0 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 579 0 1725863716105214128536071020595 Tr.lf) 0 623 0 Tr.lf) 0 578 0 (Tr.nd (Tr.nd Tr.lf 5 0 5464785 Tr.lf) 0 20 31235277549215707244855147750954279 Tr.lf)) 0 421 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 12 13 13532896248863174 Tr.lf) 0 524 0 Tr.lf) 0 355 0 (Tr.nd Tr.lf 16 357 14095879751881011 Tr.lf))) 0 289 0 (Tr.nd (Tr.nd (Tr.nd (Tr.nd Tr.lf 0 15 3652 Tr.lf) 0 644 0 Tr.lf) 0 458 0 (Tr.nd Tr.lf 3 296 5294991691638939471529779 Tr.lf)) 0 557 0 (Tr.nd (Tr.nd (Tr.nd Tr.lf 0 17 1442850011134141133 Tr.lf) 0 654 193884090409246084823635244 Tr.lf) 0 487 0 (Tr.nd Tr.lf 3 587 578717814327153854 Tr.lf))))))

theorem p0 : go T 32 4 128 17 40 45 = true := by decide +kernel

theorem g0 : go T 32 4 128 17 40 45 = true := p0

theorem fin : and (Nat.blt 84 (Nat.add 45 40)) (and (Nat.beq (get T 84).1 (nat_lit 0)) (Nat.beq (get T 84).2.1 (nat_lit 0))) = true := by
  decide +kernel

theorem chk : check T 32 4 128 17 45 40 84 = true := check_of T 32 4 128 17 45 40 84 g0 fin

theorem unsat : ¬ ∃ τ : Nat → Bool, ∀ i < 45, SatC τ (cl T 32 4 i) :=
  unsat_of_check T 32 4 128 17 45 40 84 chk

#print axioms unsat

end Rup

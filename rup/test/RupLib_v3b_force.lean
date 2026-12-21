/-!
# rup: kernel-checked RUP (LRAT without RAT) checker on Nat bitmasks (generic part)

Literal codes: `2 v` (variable `v` true), `2 v + 1` (variable `v` false).  A clause is packed into
one Nat (its literal codes are the base-`B` digits, all `≥ 2`; `0` ends the clause); a hint list is
packed the same way in base `B2` with digits `index + 1`.  All clauses (CNF first, then the
proof's lemmas) sit in one binary tree `Tr` (Braun indexing, `O(log m)` lookup); node `i` holds
clause `i` and, for a lemma, its hints.

A RUP step for clause `i` starts from the assignment falsifying it (masks `tA` = variables true,
`fA` = variables false); for each hint `h < i` the hint clause's literals not yet falsified
(`rp`, `rn`) must be empty (conflict: step ok) or one bit (unit: assign it); else the step fails.
The kernel evaluates only `Nat.land / lor / xor / beq / ble / pow / div / mod / sub / add`
(GMP-accelerated) through explicit recursors (no well-founded recursion, no instances in hot code).

`unsat_of_check`: `check … = true` ⇒ no assignment satisfies clauses `0 … k0-1`.
`unsat_of_check_gen`: the same for any clause function `f` the kernel checks equal to them.
-/

namespace Rup

noncomputable section

inductive Tr where
  | lf : Tr
  | nd : Tr → Nat → Nat → Tr → Tr

/-- Braun lookup: index 0 at the root, odd `i` → left child `i / 2`, even `i > 0` → right `i / 2 - 1` -/
def get : Tr → Nat → Nat × Nat :=
  @Tr.rec (fun _ => Nat → Nat × Nat) (fun _ => (nat_lit 0, nat_lit 0))
    (fun _ c hs _ ihl ihr i =>
      cond (Nat.beq i (nat_lit 0)) (c, hs)
        (cond (Nat.beq (Nat.mod i (nat_lit 2)) (nat_lit 1)) (ihl (Nat.div i (nat_lit 2)))
          (ihr (Nat.sub (Nat.div i (nat_lit 2)) (nat_lit 1)))))

/-- base-`B` digits of `x`, at most `n` of them, stopping at `x = 0` -/
def dec (B : Nat) : Nat → Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih x => cond (Nat.beq x (nat_lit 0)) [] (Nat.mod x B :: ih (Nat.div x B)))

def posM : List Nat → Nat :=
  @List.rec Nat (fun _ => Nat) (nat_lit 0) (fun l _ ih =>
    cond (Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0))
      (Nat.lor ih (Nat.pow (nat_lit 2) (Nat.div l (nat_lit 2)))) ih)

def negM : List Nat → Nat :=
  @List.rec Nat (fun _ => Nat) (nat_lit 0) (fun l _ ih =>
    cond (Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 1))
      (Nat.lor ih (Nat.pow (nat_lit 2) (Nat.div l (nat_lit 2)))) ih)

/-- one literal code `l` into a mask accumulator (`s = 0`: positive mask, `s = 1`: negative) -/
def addL (s l acc : Nat) : Nat :=
  cond (Nat.beq (Nat.mod l (nat_lit 2)) s) (Nat.lor acc (Nat.pow (nat_lit 2) (Nat.div l (nat_lit 2)))) acc

/-- packed version of `posM ∘ dec` / `negM ∘ dec` (no intermediate list) -/
def mskP (s B : Nat) : Nat → Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => nat_lit 0)
    (fun _ ih x => cond (Nat.beq x (nat_lit 0)) (nat_lit 0) (addL s (Nat.mod x B) (ih (Nat.div x B))))

/-- at most one bit (`Nat.log2` is not kernel-accelerated: never use it in hot code) -/
def single (x : Nat) : Bool := Nat.beq (Nat.land x (Nat.sub x (nat_lit 1))) (nat_lit 0)

/-- one hint, given its not-yet-falsified positive / negative literal masks `rp`, `rn` -/
def unitB (rp rn tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (Nat.beq rn (nat_lit 0))
    (or (Nat.beq rp (nat_lit 0)) (and (single rp) (k (Nat.lor tA rp) fA)))
    (and (Nat.beq rp (nat_lit 0)) (and (single rn) (k tA (Nat.lor fA rn))))

def stepB (p n tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  unitB (Nat.xor p (Nat.land p fA)) (Nat.xor n (Nat.land n tA)) tA fA k

def hint (T : Tr) (B F i h : Nat) (tA fA : Nat) (k : Nat → Nat → Bool) : Bool :=
  and (Nat.blt h i) (stepB (mskP 0 B F (get T h).1) (mskP 1 B F (get T h).1) tA fA k)

/-- `force e k = k e`, but the kernel first evaluates `e` to a literal `L` and passes the canonical
term `Nat.succ (lit (L-1))`: equal hints in different steps then give equal `get T h` terms, so the
kernel's whnf cache decodes each hint clause once per declaration -/
def force (e : Nat) (k : Nat → Bool) : Bool := @Nat.rec (fun _ => Bool) (k (nat_lit 0)) (fun n _ => k (Nat.succ n)) e

theorem force_eq (e : Nat) (k : Nat → Bool) : force e k = k e := by cases e <;> rfl

/-- unit propagation over the packed hint list `x` (fuel `n`) -/
def prop (T : Tr) (B F B2 i : Nat) : Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false)
    (fun _ ih x tA fA => cond (Nat.beq x (nat_lit 0)) false
      (force (Nat.sub (Nat.mod x B2) (nat_lit 1)) (fun h => hint T B F i h tA fA (ih (Nat.div x B2)))))

def rup (T : Tr) (B F B2 Fh i c hs : Nat) : Bool := prop T B F B2 i Fh hs (mskP 1 B F c) (mskP 0 B F c)

def go (T : Tr) (B F B2 Fh : Nat) : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih i => and (rup T B F B2 Fh i (get T i).1 (get T i).2) (ih (Nat.add i (nat_lit 1))))

/-- `B, F`: clause base and max clause length; `B2, Fh`: hint base and max hint count;
`k0` CNF clauses, `n` lemmas, `e` the index of an empty clause -/
def check (T : Tr) (B F B2 Fh k0 n e : Nat) : Bool :=
  and (go T B F B2 Fh n k0) (and (Nat.blt e (Nat.add k0 n)) (Nat.beq (get T e).1 (nat_lit 0)))

def leq : List Nat → List Nat → Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun b => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) b)
    (fun a _ ih b => @List.rec Nat (fun _ => Bool) false (fun x t _ => and (Nat.beq a x) (ih t)) b)

/-- the CNF clauses in the tree are `f 0, …, f (k0-1)` -/
def agree (T : Tr) (B F : Nat) (f : Nat → List Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Bool) true (fun j ih => and (leq (dec B F (get T j).1) (f j)) ih)

/-! ### semantics and soundness -/

/-- clause `c` is satisfied by `τ` -/
def SatL (τ : Nat → Bool) (c : List Nat) : Prop :=
  ∃ l ∈ c, (l % 2 = 0 ∧ τ (l / 2) = true) ∨ (l % 2 = 1 ∧ τ (l / 2) = false)

/-- the partial assignment `(tA, fA)` agrees with `τ` -/
def Agr (τ : Nat → Bool) (tA fA : Nat) : Prop :=
  ∀ v, (tA.testBit v = true → τ v = true) ∧ (fA.testBit v = true → τ v = false)

theorem mskP_eq (s B : Nat) : ∀ n x, mskP s B n x =
    @List.rec Nat (fun _ => Nat) 0 (fun l _ ih => addL s l ih) (dec B n x)
  | 0, _ => rfl
  | n + 1, x => by
    change cond (Nat.beq x 0) 0 (addL s (Nat.mod x B) (mskP s B n (Nat.div x B))) =
      @List.rec Nat (fun _ => Nat) 0 (fun l _ ih => addL s l ih)
        (cond (Nat.beq x 0) [] (Nat.mod x B :: dec B n (Nat.div x B)))
    cases Nat.beq x 0
    · change addL s (Nat.mod x B) (mskP s B n (Nat.div x B)) =
        addL s (Nat.mod x B) (@List.rec Nat (fun _ => Nat) 0 (fun l _ ih => addL s l ih)
          (dec B n (Nat.div x B)))
      rw [mskP_eq s B n]
    · rfl

theorem msk0 (B n x : Nat) : mskP 0 B n x = posM (dec B n x) := mskP_eq 0 B n x
theorem msk1 (B n x : Nat) : mskP 1 B n x = negM (dec B n x) := mskP_eq 1 B n x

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

/-- clause `j` of the tree, as a literal list -/
def cl (T : Tr) (B F j : Nat) : List Nat := dec B F (get T j).1

theorem prop_sound (T : Tr) (B F B2 i : Nat) (τ : Nat → Bool)
    (hT : ∀ h < i, SatL τ (cl T B F h)) :
    ∀ (n x tA fA : Nat), prop T B F B2 i n x tA fA = true → Agr τ tA fA → False
  | 0, _, _, _, hp, _ => by simp [prop] at hp
  | n + 1, x, tA, fA, hp, hag => by
    change cond (Nat.beq x 0) false
      (force (Nat.sub (Nat.mod x B2) 1) (fun h => hint T B F i h tA fA (prop T B F B2 i n (Nat.div x B2)))) = true at hp
    cases hx : Nat.beq x 0 <;> rw [hx] at hp
    · change force (Nat.sub (Nat.mod x B2) 1) (fun h => hint T B F i h tA fA (prop T B F B2 i n (Nat.div x B2)))
        = true at hp
      rw [force_eq] at hp
      generalize Nat.sub (Nat.mod x B2) 1 = h at hp
      unfold hint at hp
      rw [Bool.and_eq_true] at hp
      obtain ⟨hlt, hp⟩ := hp
      obtain ⟨l, hl, hsat⟩ := hT h (lt_of_blt hlt)
      rw [msk0, msk1] at hp
      change stepB (posM (cl T B F h)) (negM (cl T B F h)) tA fA _ = true at hp
      unfold stepB unitB at hp
      change cond (Nat.beq (negM (cl T B F h) ^^^ (negM (cl T B F h) &&& tA)) 0)
        (Nat.beq (posM (cl T B F h) ^^^ (posM (cl T B F h) &&& fA)) 0 ||
          (single (posM (cl T B F h) ^^^ (posM (cl T B F h) &&& fA)) &&
            prop T B F B2 i n (Nat.div x B2) (tA ||| (posM (cl T B F h) ^^^ (posM (cl T B F h) &&& fA))) fA))
        (Nat.beq (posM (cl T B F h) ^^^ (posM (cl T B F h) &&& fA)) 0 &&
          (single (negM (cl T B F h) ^^^ (negM (cl T B F h) &&& tA)) &&
            prop T B F B2 i n (Nat.div x B2) tA (fA ||| (negM (cl T B F h) ^^^ (negM (cl T B F h) &&& tA)))))
        = true at hp
      rcases hsat with ⟨he, hτ⟩ | ⟨ho, hτ⟩
      · -- positive literal `v = l / 2` true under τ: it survives in rp
        have hf : fA.testBit (l / 2) = false := by
          cases hb : fA.testBit (l / 2)
          · rfl
          · have := (hag (l / 2)).2 hb; rw [hτ] at this; exact absurd this (by decide)
        have hrp : (posM (cl T B F h) ^^^ (posM (cl T B F h) &&& fA)).testBit (l / 2) = true := by
          simp [Nat.testBit_xor, Nat.testBit_and, bit_posM hl he, hf]
        rw [ne_zero_of_bit hrp] at hp
        cases hrn : Nat.beq (negM (cl T B F h) ^^^ (negM (cl T B F h) &&& tA)) 0
        · rw [hrn] at hp; simp at hp
        · rw [hrn] at hp
          simp only [Bool.cond_true, Bool.false_or, Bool.and_eq_true] at hp
          refine prop_sound T B F B2 i τ hT n _ _ _ hp.2 (fun w => ⟨fun hw => ?_, (hag w).2⟩)
          rw [Nat.testBit_or, Bool.or_eq_true] at hw
          rcases hw with hw | hw
          · exact (hag w).1 hw
          · rw [← single_eq hp.1 hrp hw]; exact hτ
      · -- negative literal `v = l / 2` false under τ: it survives in rn
        have ht : tA.testBit (l / 2) = false := by
          cases hb : tA.testBit (l / 2)
          · rfl
          · have := (hag (l / 2)).1 hb; rw [hτ] at this; exact absurd this (by decide)
        have hrn : (negM (cl T B F h) ^^^ (negM (cl T B F h) &&& tA)).testBit (l / 2) = true := by
          simp [Nat.testBit_xor, Nat.testBit_and, bit_negM hl ho, ht]
        rw [ne_zero_of_bit hrn] at hp
        simp only [Bool.cond_false, Bool.and_eq_true] at hp
        obtain ⟨-, hs1, hp⟩ := hp
        refine prop_sound T B F B2 i τ hT n _ _ _ hp (fun w => ⟨(hag w).1, fun hw => ?_⟩)
        rw [Nat.testBit_or, Bool.or_eq_true] at hw
        rcases hw with hw | hw
        · exact (hag w).2 hw
        · rw [← single_eq hs1 hrn hw]; exact hτ
    · exact Bool.false_ne_true hp

theorem rup_sound (T : Tr) (B F B2 Fh i : Nat) (τ : Nat → Bool)
    (hT : ∀ h < i, SatL τ (cl T B F h)) (c hs : Nat) (hr : rup T B F B2 Fh i c hs = true) :
    SatL τ (dec B F c) := by
  by_contra hn
  unfold rup at hr
  rw [msk0, msk1] at hr
  refine prop_sound T B F B2 i τ hT Fh hs _ _ hr (fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
  · obtain ⟨l, hl, ho, rfl⟩ := negM_bit v _ hv
    cases hb : τ (l / 2)
    · exact absurd ⟨l, hl, Or.inr ⟨ho, hb⟩⟩ hn
    · rfl
  · obtain ⟨l, hl, he, rfl⟩ := posM_bit v _ hv
    cases hb : τ (l / 2)
    · rfl
    · exact absurd ⟨l, hl, Or.inl ⟨he, hb⟩⟩ hn

theorem go_sound (T : Tr) (B F B2 Fh : Nat) (τ : Nat → Bool) : ∀ (n i : Nat),
    go T B F B2 Fh n i = true → (∀ h < i, SatL τ (cl T B F h)) →
      ∀ h < i + n, SatL τ (cl T B F h)
  | 0, i, _, hT, h, hh => hT h (by simpa using hh)
  | n + 1, i, hg, hT, h, hh => by
    change (and (rup T B F B2 Fh i (get T i).1 (get T i).2) (go T B F B2 Fh n (i + 1))) = true at hg
    rw [Bool.and_eq_true] at hg
    have hi := rup_sound T B F B2 Fh i τ hT _ _ hg.1
    refine go_sound T B F B2 Fh τ n (i + 1) hg.2 (fun h' hh' => ?_) h (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh' with h1 | rfl
    · exact hT h' h1
    · exact hi

theorem unsat_of_check (T : Tr) (B F B2 Fh k0 n e : Nat) (h : check T B F B2 Fh k0 n e = true) :
    ¬ ∃ τ : Nat → Bool, ∀ i < k0, SatL τ (cl T B F i) := by
  rintro ⟨τ, hτ⟩
  unfold check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hg, he, hn⟩ := h
  obtain ⟨l, hl, -⟩ := go_sound T B F B2 Fh τ n k0 hg hτ e (lt_of_blt he)
  have h0 : (get T e).1 = 0 := Nat.eq_of_beq_eq_true hn
  unfold cl at hl
  rw [h0] at hl
  cases F with
  | zero => exact absurd hl (by simp [dec])
  | succ F => exact absurd hl (by simp [dec])

theorem leq_eq : ∀ a b : List Nat, leq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h
  | x :: a, y :: b, h => by
    change (and (Nat.beq x y) (leq a b)) = true at h
    rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, leq_eq a b h.2]

theorem agree_eq (T : Tr) (B F : Nat) (f : Nat → List Nat) :
    ∀ k, agree T B F f k = true → ∀ j < k, cl T B F j = f j
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    change (and (leq (dec B F (get T k).1) (f k)) (agree T B F f k)) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
    · exact agree_eq T B F f k h.2 j h1
    · exact leq_eq _ _ h.1

/-- the user-facing form: any clause function `f` the kernel checks against the tree -/
theorem unsat_of_check_gen (T : Tr) (B F B2 Fh k0 n e : Nat) (f : Nat → List Nat)
    (h : and (agree T B F f k0) (check T B F B2 Fh k0 n e) = true) :
    ¬ ∃ τ : Nat → Bool, ∀ i < k0, SatL τ (f i) := by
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
    change (and (rup T B F B2 Fh i (get T i).1 (get T i).2) (go T B F B2 Fh b (i + 1))) = true at h1
    rw [Bool.and_eq_true] at h1
    change (and (rup T B F B2 Fh i (get T i).1 (get T i).2) (go T B F B2 Fh (a + b) (i + 1))) = true
    rw [h1.1, go_join T B F B2 Fh b a (a + b) (i + 1) j rfl (by omega) h1.2 h2]
    rfl

theorem check_of (T : Tr) (B F B2 Fh k0 n e : Nat) (h1 : go T B F B2 Fh n k0 = true)
    (h2 : and (Nat.blt e (Nat.add k0 n)) (Nat.beq (get T e).1 (nat_lit 0)) = true) :
    check T B F B2 Fh k0 n e = true := by
  unfold check; rw [h1, h2]; rfl

end

end Rup

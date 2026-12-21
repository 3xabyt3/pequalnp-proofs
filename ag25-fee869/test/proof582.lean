import Mathlib

/-!
# fee869: kernel-checked search for the vacuous pieces of the "fees ≥ 1568" line (generic part)

Rows `0 … n-1` (the rows of `S = (initial ∪ B).erase u`, in search order), six slots (the sets
`L k ∩ S`, as row masks).  `search` walks the rows from `n-1` down to `0`, puts each row into a set
of slots (slots kept non-increasing as row masks: symmetry breaking), keeps for every slot the
columns allowed by all its rows so far, and after each row checks every assigned row: its needed
cells not covered by the slots containing it must be at most one bit (`goodB`).
`no_family`: `search … = false` ⇒ no six slot masks make every row good.
`glue`: the statement's hypothesis gives six such masks.
-/

namespace Fee869

def goodB (x : ℕ) : Bool := Nat.beq (x &&& (x - 1)) 0

def covr (r : ℕ) : List (ℕ × ℕ) → ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ) 0 (fun s _ ih => cond (s.1.testBit r) (ih ||| s.2) ih)

def check (sl : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => Bool) true
    (fun d _ ih => and (goodB (d.2 ^^^ (d.2 &&& covr d.1 sl))) ih)

def pick (b Z : ℕ) : List (ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → ℕ → Bool → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => (List (ℕ × ℕ) → Bool) → ℕ → Bool → Bool)
    (fun k _ _ => k [])
    (fun s _ ih k pP pb =>
      or (and (not (and (Nat.beq s.1 pP) (not pb)))
              (ih (fun l => k ((s.1 + 2 ^ b, s.2 &&& Z) :: l)) s.1 true))
         (ih (fun l => k (s :: l)) s.1 false))

def search (Zf Nf : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool :=
  @Nat.rec (fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → Bool)
    (fun _ _ => true)
    (fun b ih done sl =>
      pick b (Zf b) sl
        (fun sl' => and (check sl' ((b, Nf b) :: done)) (ih ((b, Nf b) :: done) sl')) 0 true)

/-! ### semantics -/

def hi (m t : ℕ) : ℕ := 2 ^ m * (t / 2 ^ m)

def Rel (n : ℕ) (Zf : ℕ → ℕ) (m : ℕ) (s : ℕ × ℕ) (t : ℕ) : Prop :=
  s.1 = hi m t ∧ ∀ j, s.2.testBit j = true ↔
    (j < 30 ∧ ∀ r, m ≤ r → r < n → t.testBit r = true → (Zf r).testBit j = true)

def covF (n : ℕ) (Zf : ℕ → ℕ) (F : List ℕ) (r j : ℕ) : Prop :=
  ∃ t ∈ F, t.testBit r = true ∧ j < 30 ∧
    ∀ r', r' < n → t.testBit r' = true → (Zf r').testBit j = true

def GoodAt (n : ℕ) (Zf Nf : ℕ → ℕ) (F : List ℕ) (r : ℕ) : Prop :=
  ∀ i j, ((Nf r).testBit i = true ∧ ¬ covF n Zf F r i) →
    ((Nf r).testBit j = true ∧ ¬ covF n Zf F r j) → i = j

/-! ### bit lemmas -/

lemma goodB_of (x : ℕ) (h : ∀ i j, x.testBit i = true → x.testBit j = true → i = j) :
    goodB x = true := by
  unfold goodB
  suffices hz : x &&& (x - 1) = 0 by rw [hz]; rfl
  by_cases hx : ∃ i, x.testBit i = true
  · obtain ⟨i, hi⟩ := hx
    have : x = 2 ^ i := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_two_pow]
      by_cases hj : x.testBit j = true
      · have := h i j hi hj
        subst this
        simp [hj]
      · have hne : i ≠ j := fun e => hj (e ▸ hi)
        simp only [Bool.not_eq_true] at hj
        simp [hj, hne]
    subst this
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  · simp only [not_exists] at hx
    have : x = 0 := Nat.eq_of_testBit_eq (fun j => by simpa using hx j)
    subst this
    simp

lemma hi_testBit (m t r : ℕ) (h : m ≤ r) : (hi m t).testBit r = t.testBit r := by
  unfold hi
  rw [Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  simp [h, Nat.sub_add_cancel h]

lemma hi_succ (b t : ℕ) : hi b t = hi (b + 1) t + (if t.testBit b then 2 ^ b else 0) := by
  unfold hi
  have h1 : t / 2 ^ (b + 1) = t / 2 ^ b / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have h2 := Nat.div_add_mod (t / 2 ^ b) 2
  rw [Nat.testBit_eq_decide_div_mod_eq, h1]
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ b) with h | h
  · rw [h] at h2
    simp only [h, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [pow_succ]
    conv_lhs => rw [← h2]
    ring
  · rw [h] at h2
    simp only [h, decide_true, ↓reduceIte]
    rw [pow_succ]
    conv_lhs => rw [← h2]
    ring

lemma lt_of_hi (b t t2 : ℕ) (h : hi (b + 1) t = hi (b + 1) t2) (h1 : t.testBit b = false)
    (h2 : t2.testBit b = true) : t < t2 := by
  have e1 := hi_succ b t
  have e2 := hi_succ b t2
  rw [h1] at e1
  rw [h2] at e2
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ↓reduceIte] at e1 e2
  have d1 := Nat.div_add_mod t (2 ^ b)
  have d2 := Nat.div_add_mod t2 (2 ^ b)
  have m1 := Nat.mod_lt t (Nat.two_pow_pos b)
  unfold hi at e1 e2 h
  omega

lemma rel_true {n : ℕ} {Zf : ℕ → ℕ} {b : ℕ} {s : ℕ × ℕ} {t : ℕ} (h : Rel n Zf (b + 1) s t)
    (hb : t.testBit b = true) (hbn : b < n) : Rel n Zf b (s.1 + 2 ^ b, s.2 &&& Zf b) t := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp only
    rw [hi_succ b t, hb, h1]
    simp
  · intro j
    simp only [Nat.testBit_and, Bool.and_eq_true]
    rw [h2 j]
    constructor
    · rintro ⟨⟨hj, hr⟩, hz⟩
      refine ⟨hj, fun r hr1 hr2 ht => ?_⟩
      rcases Nat.eq_or_lt_of_le hr1 with e | e
      · subst e; exact hz
      · exact hr r e hr2 ht
    · rintro ⟨hj, hr⟩
      exact ⟨⟨hj, fun r hr1 hr2 ht => hr r (by omega) hr2 ht⟩, hr b le_rfl hbn hb⟩

lemma rel_false {n : ℕ} {Zf : ℕ → ℕ} {b : ℕ} {s : ℕ × ℕ} {t : ℕ} (h : Rel n Zf (b + 1) s t)
    (hb : t.testBit b = false) : Rel n Zf b s t := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [hi_succ b t, hb, h1]
    simp
  · intro j
    rw [h2 j]
    constructor
    · rintro ⟨hj, hr⟩
      refine ⟨hj, fun r hr1 hr2 ht => ?_⟩
      rcases Nat.eq_or_lt_of_le hr1 with e | e
      · subst e; rw [hb] at ht; exact absurd ht (by simp)
      · exact hr r e hr2 ht
    · rintro ⟨hj, hr⟩
      exact ⟨hj, fun r hr1 hr2 ht => hr r (by omega) hr2 ht⟩

lemma covr_spec (r j : ℕ) : ∀ sl : List (ℕ × ℕ),
    (covr r sl).testBit j = true → ∃ s ∈ sl, s.1.testBit r = true ∧ s.2.testBit j = true
  | [], h => by simp [covr] at h
  | s :: sl, h => by
    change (cond (s.1.testBit r) (covr r sl ||| s.2) (covr r sl)).testBit j = true at h
    cases hs : s.1.testBit r
    · rw [hs] at h
      obtain ⟨s', hs', h1, h2⟩ := covr_spec r j sl h
      exact ⟨s', List.mem_cons_of_mem _ hs', h1, h2⟩
    · rw [hs] at h
      simp only [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨s', hs', h1, h2⟩ := covr_spec r j sl h
        exact ⟨s', List.mem_cons_of_mem _ hs', h1, h2⟩
      · exact ⟨s, List.mem_cons_self .., hs, h⟩

lemma covr_of {r j : ℕ} : ∀ sl : List (ℕ × ℕ), ∀ s ∈ sl, s.1.testBit r = true →
    s.2.testBit j = true → (covr r sl).testBit j = true
  | [], s, hs, _, _ => by simp at hs
  | s' :: sl, s, hs, h1, h2 => by
    change (cond (s'.1.testBit r) (covr r sl ||| s'.2) (covr r sl)).testBit j = true
    rcases List.mem_cons.1 hs with e | e
    · subst e
      rw [h1]
      simp [h2]
    · have := covr_of sl s e h1 h2
      cases s'.1.testBit r <;> simp [this]

lemma rel_cov {n : ℕ} {Zf : ℕ → ℕ} {m r j : ℕ} (hm : m ≤ r) :
    ∀ (sl : List (ℕ × ℕ)) (F : List ℕ), List.Forall₂ (Rel n Zf m) sl F →
      covF n Zf F r j → (covr r sl).testBit j = true := by
  intro sl F h
  induction h with
  | nil => intro hc; obtain ⟨t, ht, -⟩ := hc; simp at ht
  | @cons s t sl F hst _ ih =>
    intro hc
    obtain ⟨t', ht', h1, h2, h3⟩ := hc
    rcases List.mem_cons.1 ht' with e | e
    · subst e
      apply covr_of (s :: sl) s (List.mem_cons_self ..)
      · rw [hst.1, hi_testBit m t' r hm]; exact h1
      · exact (hst.2 j).2 ⟨h2, fun r' _ hr' ht => h3 r' hr' ht⟩
    · have := ih ⟨t', e, h1, h2, h3⟩
      obtain ⟨s', hs', k1, k2⟩ := covr_spec r j sl this
      exact covr_of (s :: sl) s' (List.mem_cons_of_mem _ hs') k1 k2

lemma check_true {n : ℕ} {Zf Nf : ℕ → ℕ} {m : ℕ} {F : List ℕ} {sl : List (ℕ × ℕ)}
    (hrel : List.Forall₂ (Rel n Zf m) sl F) (hG : ∀ r < n, GoodAt n Zf Nf F r) :
    ∀ done : List (ℕ × ℕ), (∀ d ∈ done, m ≤ d.1 ∧ d.1 < n ∧ d.2 = Nf d.1) →
      check sl done = true
  | [], _ => rfl
  | d :: done, hd => by
    change and (goodB (d.2 ^^^ (d.2 &&& covr d.1 sl))) (check sl done) = true
    rw [Bool.and_eq_true]
    refine ⟨?_, check_true hrel hG done (fun d' h => hd d' (List.mem_cons_of_mem _ h))⟩
    obtain ⟨h1, h2, h3⟩ := hd d (List.mem_cons_self ..)
    apply goodB_of
    intro i j hi hj
    simp only [Nat.testBit_xor, Nat.testBit_and] at hi hj
    rw [h3] at hi hj
    apply hG d.1 h2 i j
    · cases hn : (Nf d.1).testBit i <;> rw [hn] at hi
      · simp at hi
      · refine ⟨rfl, fun hc => ?_⟩
        have := rel_cov h1 sl F hrel hc
        rw [this] at hi; simp at hi
    · cases hn : (Nf d.1).testBit j <;> rw [hn] at hj
      · simp at hj
      · refine ⟨rfl, fun hc => ?_⟩
        have := rel_cov h1 sl F hrel hc
        rw [this] at hj; simp at hj

theorem pick_complete (n : ℕ) (Zf : ℕ → ℕ) (b : ℕ) (hb : b < n) :
    ∀ (F : List ℕ) (sl : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → Bool) (pP : ℕ) (pb : Bool),
      List.Forall₂ (Rel n Zf (b + 1)) sl F → F.Pairwise (fun a c => c ≤ a) →
      (∀ t ∈ F.head?, pb = false → pP = hi (b + 1) t → t.testBit b = false) →
      (∀ sl', List.Forall₂ (Rel n Zf b) sl' F → k sl' = true) →
      pick b (Zf b) sl k pP pb = true
  | [], sl, k, pP, pb, hrel, _, _, hk => by
    cases hrel
    exact hk [] List.Forall₂.nil
  | t :: F, sl, k, pP, pb, hrel, hpw, hprev, hk => by
    cases hrel with
    | cons hst htail =>
    rename_i s sl'
    change or (and (not (and (Nat.beq s.1 pP) (not pb)))
              (pick b (Zf b) sl' (fun l => k ((s.1 + 2 ^ b, s.2 &&& Zf b) :: l)) s.1 true))
         (pick b (Zf b) sl' (fun l => k (s :: l)) s.1 false) = true
    rw [List.pairwise_cons] at hpw
    cases htb : t.testBit b
    · -- bit b of t is 0: second branch
      rw [Bool.or_eq_true]
      right
      apply pick_complete n Zf b hb F sl' _ s.1 false htail hpw.2
      · intro t2 ht2 _ hP
        cases h2 : t2.testBit b
        · rfl
        · exfalso
          have hmem : t2 ∈ F := by
            cases F with
            | nil => simp at ht2
            | cons a F => simp at ht2; subst ht2; exact List.mem_cons_self ..
          have hle := hpw.1 t2 hmem
          have := lt_of_hi b t t2 (by rw [← hst.1]; exact hP) htb h2
          omega
      · intro l hl
        exact hk (s :: l) (List.Forall₂.cons (rel_false hst htb) hl)
    · -- bit b of t is 1: first branch
      rw [Bool.or_eq_true]
      left
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases pb
        · cases he : Nat.beq s.1 pP
          · rfl
          · exfalso
            have e : s.1 = pP := Nat.eq_of_beq_eq_true he
            have := hprev t (by simp) rfl (by rw [← e, hst.1])
            rw [htb] at this
            exact absurd this (by simp)
        · simp
      · apply pick_complete n Zf b hb F sl' _ s.1 true htail hpw.2
        · intro t2 _ h; exact absurd h (by simp)
        · intro l hl
          exact hk _ (List.Forall₂.cons (rel_true hst htb hb) hl)

theorem search_complete (n : ℕ) (Zf Nf : ℕ → ℕ) (F : List ℕ)
    (hF : F.Pairwise (fun a c => c ≤ a)) (hG : ∀ r < n, GoodAt n Zf Nf F r) :
    ∀ m, m ≤ n → ∀ (done sl : List (ℕ × ℕ)), List.Forall₂ (Rel n Zf m) sl F →
      (∀ d ∈ done, m ≤ d.1 ∧ d.1 < n ∧ d.2 = Nf d.1) → search Zf Nf m done sl = true
  | 0, _, _, _, _, _ => rfl
  | b + 1, hm, done, sl, hrel, hd => by
    change pick b (Zf b) sl
        (fun sl' => and (check sl' ((b, Nf b) :: done)) (search Zf Nf b ((b, Nf b) :: done) sl'))
        0 true = true
    have hd' : ∀ d ∈ (b, Nf b) :: done, b ≤ d.1 ∧ d.1 < n ∧ d.2 = Nf d.1 := by
      intro d hdm
      rcases List.mem_cons.1 hdm with e | e
      · subst e; exact ⟨le_rfl, by omega, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := hd d e
        exact ⟨by omega, h2, h3⟩
    apply pick_complete n Zf b (by omega) F sl _ 0 true hrel hF
    · intro t _ h; exact absurd h (by simp)
    · intro sl' hsl'
      rw [Bool.and_eq_true]
      exact ⟨check_true hsl' hG _ hd',
        search_complete n Zf Nf F hF hG b (by omega) _ sl' hsl' hd'⟩

lemma covF_perm {n : ℕ} {Zf : ℕ → ℕ} {F G : List ℕ} (h : F.Perm G) (r j : ℕ) :
    covF n Zf F r j ↔ covF n Zf G r j := by
  unfold covF
  simp only [h.mem_iff]

lemma rel_init (n : ℕ) (Zf : ℕ → ℕ) : ∀ F : List ℕ, (∀ t ∈ F, t < 2 ^ n) →
    List.Forall₂ (Rel n Zf n) (List.replicate F.length (0, 2 ^ 30 - 1)) F
  | [], _ => List.Forall₂.nil
  | t :: F, h => by
    simp only [List.length_cons, List.replicate_succ]
    refine List.Forall₂.cons ⟨?_, ?_⟩ (rel_init n Zf F (fun t' h' => h t' (List.mem_cons_of_mem _ h')))
    · simp only [hi]
      rw [Nat.div_eq_of_lt (h t (List.mem_cons_self ..))]
      simp
    · intro j
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨h, fun r h1 h2 => absurd h2 (by omega)⟩
      · intro h; exact h.1

/-- `search … = false`: no six slot masks below `2 ^ n` make every row good. -/
theorem no_family (n : ℕ) (Zf Nf : ℕ → ℕ)
    (hs : search Zf Nf n [] (List.replicate 6 (0, 2 ^ 30 - 1)) = false)
    (G : List ℕ) (hlen : G.length = 6) (hlt : ∀ t ∈ G, t < 2 ^ n)
    (hG : ∀ r < n, GoodAt n Zf Nf G r) : False := by
  let F := G.mergeSort (fun a c => decide (c ≤ a))
  have hp : F.Perm G := List.mergeSort_perm _ _
  have hsorted : F.Pairwise (fun a c => c ≤ a) := by
    have := List.pairwise_mergeSort (le := fun a c : ℕ => decide (c ≤ a))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) G
    simpa using this
  have hGF : ∀ r < n, GoodAt n Zf Nf F r := by
    intro r hr i j hi hj
    simp only [covF_perm hp] at hi hj
    exact hG r hr i j hi hj
  have hrel : List.Forall₂ (Rel n Zf n) (List.replicate 6 (0, 2 ^ 30 - 1)) F := by
    have hlenF : F.length = 6 := by rw [hp.length_eq, hlen]
    rw [← hlenF]
    exact rel_init n Zf F (fun t ht => hlt t (hp.mem_iff.1 ht))
  have := search_complete n Zf Nf F hsorted hGF n le_rfl [] _ hrel (by simp)
  rw [hs] at this
  exact absurd this (by simp)

/-! ### splitting the search into several kernel checks -/

/-- the children of `pick`, in the same order -/
def kids (b Z : ℕ) : List (ℕ × ℕ) → ℕ → Bool → List (List (ℕ × ℕ))
  | [], _, _ => [[]]
  | s :: sl, pP, pb =>
      cond (not (and (Nat.beq s.1 pP) (not pb)))
        ((kids b Z sl s.1 true).map (fun l => (s.1 + 2 ^ b, s.2 &&& Z) :: l)) [] ++
      (kids b Z sl s.1 false).map (fun l => s :: l)

lemma pick_eq_any (b Z : ℕ) : ∀ (sl : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → Bool) (pP : ℕ) (pb : Bool),
    pick b Z sl k pP pb = (kids b Z sl pP pb).any k
  | [], k, pP, pb => by simp [kids]; rfl
  | s :: sl, k, pP, pb => by
    change or (and (not (and (Nat.beq s.1 pP) (not pb)))
              (pick b Z sl (fun l => k ((s.1 + 2 ^ b, s.2 &&& Z) :: l)) s.1 true))
         (pick b Z sl (fun l => k (s :: l)) s.1 false) = _
    rw [pick_eq_any b Z sl, pick_eq_any b Z sl]
    simp only [kids, List.any_append, List.any_map]
    cases (not (and (Nat.beq s.1 pP) (not pb))) <;> simp [Function.comp_def]

lemma and_false_of {x y : Bool} (h : y = false) : and x y = false := by
  rw [h]; exact Bool.and_false x

lemma allLt_zero {P : ℕ → Prop} : ∀ i < 0, P i := fun i h => absurd h (Nat.not_lt_zero i)

lemma allLt_succ {P : ℕ → Prop} {K : ℕ} (h : ∀ i < K, P i) (hK : P K) : ∀ i < K + 1, P i :=
  fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h i) (fun e => e ▸ hK)

theorem split_node (Zf Nf : ℕ → ℕ) (b : ℕ) (done sl : List (ℕ × ℕ)) (K : ℕ)
    (hK : (kids b (Zf b) sl 0 true).length = K)
    (h : ∀ i < K, and (check ((kids b (Zf b) sl 0 true).getD i []) ((b, Nf b) :: done))
        (search Zf Nf b ((b, Nf b) :: done) ((kids b (Zf b) sl 0 true).getD i [])) = false) :
    search Zf Nf (b + 1) done sl = false := by
  change pick b (Zf b) sl
      (fun sl' => and (check sl' ((b, Nf b) :: done)) (search Zf Nf b ((b, Nf b) :: done) sl'))
      0 true = false
  rw [pick_eq_any]
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i (hK ▸ hi)
  rw [List.getD_eq_getElem _ _ hi] at this
  simp [this]

end Fee869

/-! ### glue: the statement's objects (copied from the statement, closed) -/

namespace Fee869

abbrev initialC : Finset (Fin 25) := {0,1,5,6,13,23}
abbrev zeroC (i : Fin 25) (j : Fin 30) : Prop :=
    if j.val < 25 then i.val % 5 ≠ (j.val / 5 * (i.val / 5) + j.val % 5) % 5
    else i.val / 5 ≠ j.val - 25
abbrev coversC (S : Finset (Fin 25)) (i : Fin 25) (j : Fin 30) : Prop := i ∈ S ∧ ∀ x ∈ S, zeroC x j
abbrev pinsC : Finset (Fin 25 × Fin 30) := {(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)}
abbrev optionsC : List ℕ := [1164,1304,1416,1808,3084,3336,4364,5648,6156,6408,6528,16784,17160,17680,18696,18704,19200,20500,20996,21248,34056,82184,82688,98568,99584,132232,133132,133380,137472,164872,164992,165892,166144,169984,197760,278800,295944,297216,297984,328208,332800,394248,397568,525448,540936,544772,557320,557328,558088,590088,606216,606464,656392,656400,656512,656896,659968,672000,787464,787968,1050888,1051904,1067024,1083648,1148928,1181952,1184768,1246208,1442816,1445888,1573904,1708032,2099464,2099472,2113560,2361352,2492416,2753536,4210952,6292736,16793864,16795904,17302536,17334528,18876672,19398912,20971784]
abbrev pairC := fun n : ℕ =>
    let h := if n < 398 then n else n + 1
    let code := optionsC.getD (h / 10) 0
    let B := Finset.univ.filter fun i : Fin 25 => code.testBit i.val = true
    (B, ((initialC ∪ B).sort (· ≤ ·)).getD (h % 10) 0)
abbrev restC := fun (B : Finset (Fin 25)) (L : Fin 6 → Finset (Fin 25)) (i : Fin 25) =>
    Finset.univ.filter fun j : Fin 30 =>
      (i,j) ∈ pinsC ∨ (zeroC i j ∧ ¬ coversC initialC i j ∧ ¬ coversC B i j ∧ ∀ k, ¬ coversC (L k) i j)

def bitsOf : List Bool → ℕ := @List.rec Bool (fun _ => ℕ) 0 (fun b _ ih => Nat.bit b ih)

lemma testBit_bitsOf : ∀ (l : List Bool) (r : ℕ), (bitsOf l).testBit r = l.getD r false
  | [], r => by simp [bitsOf]
  | b :: l, 0 => by
    show (Nat.bit b (bitsOf l)).testBit 0 = _
    rw [Nat.testBit_bit_zero]; rfl
  | b :: l, r + 1 => by
    show (Nat.bit b (bitsOf l)).testBit (r + 1) = _
    rw [Nat.testBit_bit_succ, testBit_bitsOf l r]; rfl

/-- slot mask of `L k` over the rows `Sr 0 … Sr (n-1)` -/
def tm (n : ℕ) (Sr : ℕ → Fin 25) (L : Fin 6 → Finset (Fin 25)) (k : Fin 6) : ℕ :=
  bitsOf ((List.range n).map (fun r => decide (Sr r ∈ L k)))

lemma testBit_tm (n : ℕ) (Sr : ℕ → Fin 25) (L : Fin 6 → Finset (Fin 25)) (k : Fin 6) (r : ℕ) :
    (tm n Sr L k).testBit r = true ↔ r < n ∧ Sr r ∈ L k := by
  unfold tm
  rw [testBit_bitsOf]
  by_cases hr : r < n
  · simp [List.getD_eq_getElem?_getD, hr]
  · simp [List.getD_eq_getElem?_getD, hr]

theorem glue (n : ℕ) (Sr : ℕ → Fin 25) (Zf Nf : ℕ → ℕ) (Pc : ℕ → Fin 30)
    (B : Finset (Fin 25)) (L : Fin 6 → Finset (Fin 25))
    (hs : search Zf Nf n [] (List.replicate 6 (0, 2 ^ 30 - 1)) = false)
    (hZ : ∀ r : Fin n, ∀ j : Fin 30, zeroC (Sr r.val) j → (Zf r.val).testBit j.val = true)
    (hN : ∀ r : Fin n, ∀ j : Fin 30, (Nf r.val).testBit j.val = true →
      zeroC (Sr r.val) j ∧ ¬ coversC initialC (Sr r.val) j ∧ ¬ coversC B (Sr r.val) j)
    (hP : ∀ r : Fin n, (Nf r.val).testBit 30 = true →
      (Sr r.val, Pc r.val) ∈ pinsC ∧ (Nf r.val).testBit (Pc r.val).val = false)
    (hlt : ∀ r : Fin n, Nf r.val < 2 ^ 31)
    (hL : ∀ r : Fin n, (restC B L (Sr r.val)).card ≤ 1) : False := by
  let G := List.ofFn (fun k : Fin 6 => tm n Sr L k)
  apply no_family n Zf Nf hs G (by simp [G])
  · intro t ht
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ht
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    cases h : (tm n Sr L k).testBit i
    · rfl
    · exact absurd ((testBit_tm n Sr L k i).1 h).1 (by omega)
  · intro r hr i j hi hj
    -- the map from set bits of the uncovered needs to columns of `rest`
    have key : ∀ i, ((Nf r).testBit i = true ∧ ¬ covF n Zf G r i) →
        (if h : i < 30 then (⟨i, h⟩ : Fin 30) else Pc r) ∈ restC B L (Sr r) ∧ i ≤ 30 := by
      intro i ⟨h1, h2⟩
      have hi31 : i < 31 := by
        by_contra hc
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlt ⟨r, hr⟩)
          (Nat.pow_le_pow_right (by norm_num) (by omega : 31 ≤ i)))
        rw [this] at h1; exact absurd h1 (by simp)
      refine ⟨?_, by omega⟩
      by_cases h30 : i < 30
      · simp only [h30, ↓reduceDIte]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        right
        obtain ⟨z1, z2, z3⟩ := hN ⟨r, hr⟩ ⟨i, h30⟩ h1
        refine ⟨z1, z2, z3, fun k hk => h2 ⟨tm n Sr L k, ?_, ?_, h30, ?_⟩⟩
        · exact List.mem_ofFn.2 ⟨k, rfl⟩
        · exact (testBit_tm n Sr L k r).2 ⟨hr, hk.1⟩
        · intro r' hr' ht
          exact hZ ⟨r', hr'⟩ ⟨i, h30⟩ (hk.2 _ ((testBit_tm n Sr L k r').1 ht).2)
      · simp only [h30, ↓reduceDIte]
        have : i = 30 := by omega
        subst this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        left
        exact (hP ⟨r, hr⟩ h1).1
    obtain ⟨ki, ki30⟩ := key i hi
    obtain ⟨kj, kj30⟩ := key j hj
    have heq := Finset.card_le_one.1 (hL ⟨r, hr⟩) _ ki _ kj
    by_cases h1 : i < 30 <;> by_cases h2 : j < 30
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Fin.val heq
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj30 : j = 30 := by omega
      subst hj30
      have := (hP ⟨r, hr⟩ hj.1).2
      rw [← heq] at this
      rw [this] at hi; exact absurd hi.1 (by simp)
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hi30 : i = 30 := by omega
      subst hi30
      have := (hP ⟨r, hr⟩ hi.1).2
      rw [heq] at this
      rw [this] at hj; exact absurd hj.1 (by simp)
    · omega

end Fee869

/-! ### instance: index 582, B = {3,10,18,19}, u = 5, rows of S in search order -/

namespace Fee869.I582

def SL : List (Fin 25) := [3,10,18,19,0,1,6,13,23]
def Zs : List ℕ := [1031528183,934803198,802680791,801071023,1039104990,1038022589,1002160093,938327991,532609527]
def Ns : List ℕ := [409507953,312782968,180660561,179050793,744974922,743892521,708030025,644197923,238479459]
def PL : List (Fin 30) := [0,0,0,0,0,0,0,0,0]
abbrev Sr (r : ℕ) : Fin 25 := SL.getD r 0
abbrev Zf (r : ℕ) : ℕ := Zs.getD r 0
abbrev Nf (r : ℕ) : ℕ := Ns.getD r 0
abbrev Pc (r : ℕ) : Fin 30 := PL.getD r 0

theorem search_ok_c0 : and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 0 []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 0 [])) = false := by
  decide +kernel

theorem search_ok_c1 : and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 1 []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 1 [])) = false := by
  decide +kernel

theorem search_ok_c2 : and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 2 []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 2 [])) = false := by
  decide +kernel

theorem search_ok_3_c0 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 0 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 0 [])) = false := by
  decide +kernel

theorem search_ok_3_c1 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 1 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 1 [])) = false := by
  decide +kernel

theorem search_ok_3_c2 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 2 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 2 [])) = false := by
  decide +kernel

theorem search_ok_3_c3 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 3 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 3 [])) = false := by
  decide +kernel

theorem search_ok_3_c4 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 4 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 4 [])) = false := by
  decide +kernel

theorem search_ok_3_c5 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 5 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 5 [])) = false := by
  decide +kernel

theorem search_ok_3_c6 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 6 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 6 [])) = false := by
  decide +kernel

theorem search_ok_3_c7 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 7 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 7 [])) = false := by
  decide +kernel

theorem search_ok_3_c8 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 8 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 8 [])) = false := by
  decide +kernel

theorem search_ok_3_c9 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 9 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 9 [])) = false := by
  decide +kernel

theorem search_ok_3_c10 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 10 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 10 [])) = false := by
  decide +kernel

theorem search_ok_3_c11 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 11 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 11 [])) = false := by
  decide +kernel

theorem search_ok_3_c12 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 12 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 12 [])) = false := by
  decide +kernel

theorem search_ok_3_c13 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 13 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 13 [])) = false := by
  decide +kernel

theorem search_ok_3_c14 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 14 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 14 [])) = false := by
  decide +kernel

theorem search_ok_3_c15 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 15 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD 15 [])) = false := by
  decide +kernel

theorem search_ok_3 : search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) = false :=
  split_node Zf Nf 7 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 16 (by decide +kernel)
    (allLt_succ (P := (fun i => and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD i []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) 0 true).getD i [])) = false)) (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ allLt_zero search_ok_3_c0) search_ok_3_c1) search_ok_3_c2) search_ok_3_c3) search_ok_3_c4) search_ok_3_c5) search_ok_3_c6) search_ok_3_c7) search_ok_3_c8) search_ok_3_c9) search_ok_3_c10) search_ok_3_c11) search_ok_3_c12) search_ok_3_c13) search_ok_3_c14) search_ok_3_c15)

theorem search_ok_c3 : and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 3 [])) = false :=
  and_false_of search_ok_3

theorem search_ok_4_c0 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 0 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 0 [])) = false := by
  decide +kernel

theorem search_ok_4_c1 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 1 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 1 [])) = false := by
  decide +kernel

theorem search_ok_4_c2 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 2 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 2 [])) = false := by
  decide +kernel

theorem search_ok_4_c3 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 3 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 3 [])) = false := by
  decide +kernel

theorem search_ok_4_c4 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 4 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 4 [])) = false := by
  decide +kernel

theorem search_ok_4_c5 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 5 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 5 [])) = false := by
  decide +kernel

theorem search_ok_4_c6 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 6 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 6 [])) = false := by
  decide +kernel

theorem search_ok_4_c7 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 7 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 7 [])) = false := by
  decide +kernel

theorem search_ok_4_c8 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 8 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 8 [])) = false := by
  decide +kernel

theorem search_ok_4_c9 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 9 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 9 [])) = false := by
  decide +kernel

theorem search_ok_4_c10 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 10 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 10 [])) = false := by
  decide +kernel

theorem search_ok_4_c11 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 11 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 11 [])) = false := by
  decide +kernel

theorem search_ok_4_c12 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 12 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 12 [])) = false := by
  decide +kernel

theorem search_ok_4_c13 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 13 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 13 [])) = false := by
  decide +kernel

theorem search_ok_4_c14 : and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 14 []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD 14 [])) = false := by
  decide +kernel

theorem search_ok_4 : search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) = false :=
  split_node Zf Nf 7 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 15 (by decide +kernel)
    (allLt_succ (P := (fun i => and (check ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD i []) ((7, Nf 7) :: ((8, Nf 8) :: []))) (search Zf Nf 7 ((7, Nf 7) :: ((8, Nf 8) :: [])) ((kids 7 (Zf 7) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) 0 true).getD i [])) = false)) (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ allLt_zero search_ok_4_c0) search_ok_4_c1) search_ok_4_c2) search_ok_4_c3) search_ok_4_c4) search_ok_4_c5) search_ok_4_c6) search_ok_4_c7) search_ok_4_c8) search_ok_4_c9) search_ok_4_c10) search_ok_4_c11) search_ok_4_c12) search_ok_4_c13) search_ok_4_c14)

theorem search_ok_c4 : and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 4 [])) = false :=
  and_false_of search_ok_4

theorem search_ok_c5 : and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 5 []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 5 [])) = false := by
  decide +kernel

theorem search_ok_c6 : and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 6 []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD 6 [])) = false := by
  decide +kernel

theorem search_ok : search Zf Nf 9 [] (List.replicate 6 (0, 2 ^ 30 - 1)) = false :=
  split_node Zf Nf 8 [] (List.replicate 6 (0, 2 ^ 30 - 1)) 7 (by decide +kernel)
    (allLt_succ (P := (fun i => and (check ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD i []) ((8, Nf 8) :: [])) (search Zf Nf 8 ((8, Nf 8) :: []) ((kids 8 (Zf 8) (List.replicate 6 (0, 2 ^ 30 - 1)) 0 true).getD i [])) = false)) (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ (allLt_succ allLt_zero search_ok_c0) search_ok_c1) search_ok_c2) search_ok_c3) search_ok_c4) search_ok_c5) search_ok_c6)

theorem hB : (pairC 582).1 = ({3,10,18,19} : Finset (Fin 25)) := by decide +kernel

theorem hU : initialC ∪ ({3,10,18,19} : Finset (Fin 25)) =
    ([0,1,3,5,6,10,13,18,19,23] : List (Fin 25)).toFinset := by decide +kernel

theorem hu : (pairC 582).2 = 5 := by
  show ((initialC ∪ (pairC 582).1).sort (· ≤ ·)).getD 3 0 = 5
  rw [hB, hU, (List.toFinset_sort _ (by decide)).2 (by decide)]
  rfl

theorem hS : ∀ r : Fin 9, Sr r.val ∈ (initialC ∪ ({3,10,18,19} : Finset (Fin 25))).erase 5 := by decide +kernel

theorem hZ : ∀ r : Fin 9, ∀ j : Fin 30, zeroC (Sr r.val) j → (Zf r.val).testBit j.val = true := by
  decide +kernel

theorem hN : ∀ r : Fin 9, ∀ j : Fin 30, (Nf r.val).testBit j.val = true →
    zeroC (Sr r.val) j ∧ ¬ coversC initialC (Sr r.val) j ∧ ¬ coversC {3,10,18,19} (Sr r.val) j := by
  decide +kernel

theorem hP : ∀ r : Fin 9, (Nf r.val).testBit 30 = true →
    (Sr r.val, Pc r.val) ∈ pinsC ∧ (Nf r.val).testBit (Pc r.val).val = false := by
  decide +kernel

theorem hlt : ∀ r : Fin 9, Nf r.val < 2 ^ 31 := by decide +kernel

theorem key (L : Fin 6 → Finset (Fin 25))
    (hL : ∀ i ∈ (initialC ∪ (pairC 582).1).erase (pairC 582).2, (restC (pairC 582).1 L i).card ≤ 1) :
    False := by
  rw [hu, hB] at hL
  exact glue 9 Sr Zf Nf Pc {3,10,18,19} L search_ok hZ hN hP hlt (fun r => hL _ (hS r))

end Fee869.I582

theorem OG.S0123456789abcdef0123456789abc582 :
  let initial : Finset (Fin 25) := {0,1,5,6,13,23}
  let zero (i : Fin 25) (j : Fin 30) :=
    if j.val < 25 then i.val % 5 ≠ (j.val / 5 * (i.val / 5) + j.val % 5) % 5
    else i.val / 5 ≠ j.val - 25
  let covers (S : Finset (Fin 25)) (i : Fin 25) (j : Fin 30) := i ∈ S ∧ ∀ x ∈ S, zero x j
  let pins : Finset (Fin 25 × Fin 30) := {(2,18),(11,7),(12,12),(14,24),(17,27),(20,9)}
  let fees : List ℕ := [0,12,15,18,21,24,30,34,40,40,48,54,58,61,64,70,74,80,80,88,94,98,101,104,110,114,120,120,128,134,138]
  let options : List ℕ := [1164,1304,1416,1808,3084,3336,4364,5648,6156,6408,6528,16784,17160,17680,18696,18704,19200,20500,20996,21248,34056,82184,82688,98568,99584,132232,133132,133380,137472,164872,164992,165892,166144,169984,197760,278800,295944,297216,297984,328208,332800,394248,397568,525448,540936,544772,557320,557328,558088,590088,606216,606464,656392,656400,656512,656896,659968,672000,787464,787968,1050888,1051904,1067024,1083648,1148928,1181952,1184768,1246208,1442816,1445888,1573904,1708032,2099464,2099472,2113560,2361352,2492416,2753536,4210952,6292736,16793864,16795904,17302536,17334528,18876672,19398912,20971784]
  let pair := fun n : ℕ =>
    let h := if n < 398 then n else n + 1
    let code := options.getD (h / 10) 0
    let B := Finset.univ.filter fun i : Fin 25 => code.testBit i.val = true
    (B, ((initial ∪ B).sort (· ≤ ·)).getD (h % 10) 0)
  let rest := fun (B : Finset (Fin 25)) (L : Fin 6 → Finset (Fin 25)) (i : Fin 25) =>
    Finset.univ.filter fun j : Fin 30 =>
      (i,j) ∈ pins ∨ (zero i j ∧ ¬ covers initial i j ∧ ¬ covers B i j ∧ ∀ k, ¬ covers (L k) i j)
  let B := (pair 582).1
  let u := (pair 582).2
  ∀ L : Fin 6 → Finset (Fin 25),
  (∀ i ∈ (initial ∪ B).erase u, (rest B L i).card ≤ 1) →
  1568 ≤ ∑ i : Fin 25, fees.getD (rest B L i).card 0 := by
  intro initial zero covers pins fees options pair rest B u L hL
  exact (Fee869.I582.key L hL).elim

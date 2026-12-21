/-!
# CubeLib: finite-domain CSP certificates on top of RupLib (tools/cube, 2026-12-17)

A CSP over integer-valued *groups* `g < NG`; every group's value is a linear form (optionally mod `q`)
in an unknown `x : Nat → Int` (for the cube families `x m = F (ofMask m)`).  A SAT variable `v` is the
atom `val g = c` (`(g, c)` stored in the tree `VT`).  Every CNF clause carries a tag (tree `AT`): tag 0 =
one-hot clause of one group, tag `k > 0` = clause implied by constraint `k` (tree `CT`).  A clause is
*valid* for constraint `k` when every tuple of values (in the domains) that falsifies the clause
falsifies the predicate of `k`: checked by enumerating the falsifying region.

Constraint kinds: `0` = definitional (`linrel`, the out group's form is the combination of the input
forms: kernel identity check), `1` = fact-backed (the scope's forms equal the forms of fact `i`, whose
truth the caller proves from the statement).

`cube_sat`: domain facts + constraint facts + `clausesOK` ⇒ the atom assignment satisfies every CNF
clause, so with `unsat_of_check` the statement's hypotheses are contradictory.
-/

namespace Rup

noncomputable section

/-! ### decoding -/

def zz (d : Nat) : Int := if d % 2 = 0 then ((d / 2 : Nat) : Int) else -((d / 2 : Nat) : Int) - 1

def decN (B n x : Nat) : List Nat := (dec B n x).map (fun d => d - 1)
def decI (B n x : Nat) : List Int := (dec B n x).map (fun d => zz (d - 1))

def pairs : List Int → List (Int × Nat)
  | a :: b :: r => (a, b.toNat) :: pairs r
  | _ => []

/-- linear form: terms (coef, mask) and constant -/
abbrev Lin := List (Int × Nat) × Int

def evalTs (x : Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | (c, m) :: r => c * x m + evalTs x r

def evalL (x : Nat → Int) (l : Lin) : Int := evalTs x l.1 + l.2

def evalD (x : Nat → Int) (d : Lin × Nat) : Int :=
  if d.2 = 0 then evalL x d.1 else evalL x d.1 % (d.2 : Int)

/-! ### instance data -/

structure CS where
  VT : Tr      -- var v ↦ (group, zigzag value, _)
  GT : Tr      -- group g ↦ (packed domain, packed terms c₁ m₁ c₂ m₂ …, packed [const, q, defk])
  CT : Tr      -- constraint k ↦ (packed scope, packed params, packed [kind, fact, pcode])
  AT : Tr      -- clause j ↦ (tag, _, _)
  B : Nat      -- digit base
  Fu : Nat     -- fuel (max packed list length)
  NG : Nat     -- number of groups
  NC : Nat     -- number of constraints (tags 1 … NC-1)

def CS.vg (S : CS) (v : Nat) : Nat := (get S.VT v).1
def CS.vc (S : CS) (v : Nat) : Int := zz (get S.VT v).2.1
def CS.dom (S : CS) (g : Nat) : List Int := decI S.B S.Fu (get S.GT g).1
def CS.cqd (S : CS) (g : Nat) : List Int := decI S.B S.Fu (get S.GT g).2.2
def CS.desc (S : CS) (g : Nat) : Lin × Nat :=
  ((pairs (decI S.B S.Fu (get S.GT g).2.1), (S.cqd g).headD 0), ((S.cqd g).getD 1 0).toNat)
def CS.defk (S : CS) (g : Nat) : Nat := ((S.cqd g).getD 2 0).toNat
def CS.scope (S : CS) (k : Nat) : List Nat := decN S.B S.Fu (get S.CT k).1
def CS.params (S : CS) (k : Nat) : List Int := decI S.B S.Fu (get S.CT k).2.1
def CS.meta (S : CS) (k : Nat) : List Int := decI S.B S.Fu (get S.CT k).2.2
def CS.kind (S : CS) (k : Nat) : Int := (S.meta k).headD 0
def CS.fact (S : CS) (k : Nat) : Nat := ((S.meta k).getD 1 0).toNat
def CS.pcode (S : CS) (k : Nat) : Int := (S.meta k).getD 2 0
def CS.tag (S : CS) (j : Nat) : Nat := (get S.AT j).1

def CS.val (S : CS) (x : Nat → Int) (g : Nat) : Int := evalD x (S.desc g)

/-! ### predicates -/

def linsum : List Int → List Int → Int
  | a :: as, t :: ts => a * t + linsum as ts
  | _, _ => 0

def tabl : List Int → Int → Int → Bool
  | a :: b :: r, u, w => (a == u && b == w) || tabl r u w
  | _, _, _ => false

/-- pcode 1 member, 2 non-member, 3 linrel `[b, q, a₁ … aₙ]` on `t₁ … tₙ, out`,
4 table (flat pairs) on `(t₀, t₁)`, 5 count `[q, n]` (#tᵢ with q ∤ tᵢ = n), 6 case `[c]`:
`(9 ∤ t₁) = (t₀ = c)` -/
def evalP (pc : Int) (ps : List Int) (t : List Int) : Bool :=
  if pc = 1 then ps.elem (t.headD 0)
  else if pc = 2 then !(ps.elem (t.headD 0))
  else if pc = 3 then
    (let y := linsum (ps.drop 2) t + ps.headD 0
     let q := ps.getD 1 0
     t.getLastD 0 == (if q = 0 then y else y % q))
  else if pc = 4 then tabl ps (t.getD 0 0) (t.getD 1 0)
  else if pc = 5 then decide (((t.filter (fun u => u % ps.headD 0 != 0)).length : Int) = ps.getD 1 0)
  else if pc = 6 then ((t.getD 1 0) % 9 != 0) == (t.getD 0 0 == ps.headD 0)
  else false

def CS.Holds (S : CS) (x : Nat → Int) (k : Nat) : Prop :=
  evalP (S.pcode k) (S.params k) ((S.scope k).map (S.val x)) = true

/-! ### clause validity -/

/-- all tuples of the product of `Ls` satisfy `p` -/
def allT : List (List Int) → (List Int → Bool) → Bool
  | [], p => p []
  | L :: Ls, p => L.all (fun u => allT Ls (fun t => p (u :: t)))

theorem allT_sound : ∀ (Ls : List (List Int)) (p : List Int → Bool) (t : List Int),
    List.Forall₂ (fun u L => u ∈ L) t Ls → allT Ls p = true → p t = true
  | [], p, t, h, hc => by cases h; simpa [allT] using hc
  | L :: Ls, p, t, h, hc => by
    cases h with
    | cons hu ht =>
      rename_i u t'
      simp only [allT, List.all_eq_true] at hc
      exact allT_sound Ls (fun t => p (u :: t)) t' ht (hc u hu)

/-- candidate values of group `g` under the clause's falsifying assignment: the value a negative
literal forces, else the whole domain -/
def CS.cand (S : CS) (c : List Nat × List Nat) (g : Nat) : List Int :=
  match c.2.find? (fun v => S.vg v == g) with
  | some v => [S.vc v]
  | none => S.dom g

def CS.cond (S : CS) (c : List Nat × List Nat) (g : Nat) (u : Int) : Bool :=
  c.1.all (fun v => S.vg v != g || S.vc v != u) && c.2.all (fun v => S.vg v != g || S.vc v == u)

def CS.region (S : CS) (c : List Nat × List Nat) (g : Nat) : List Int :=
  (S.cand c g).filter (S.cond c g)

/-- `u ∈ region c g` without building the region -/
def CS.inReg (S : CS) (c : List Nat × List Nat) (g : Nat) (u : Int) : Bool :=
  (S.cand c g).elem u && S.cond c g u

/-- value of a `linrel` (pcode 3) function on the inputs -/
def fval (ps : List Int) (t : List Int) : Int :=
  let y := linsum (ps.drop 2) t + ps.headD 0
  let q := ps.getD 1 0
  if q = 0 then y else y % q

/-- every tuple of the product of `Ls` fails `p` -/
def allF : List (List Int) → (List Int → Bool) → Bool
  | [], p => !(p [])
  | L :: Ls, p => L.all (fun u => allF Ls (fun t => p (u :: t)))

def CS.clauseOK (S : CS) (c : List Nat × List Nat) (t : Nat) : Bool :=
  if t = 0 then
    (let g := S.vg ((c.1 ++ c.2).headD 0)
     decide (g < S.NG) &&
       ((c.1.map S.vc == S.dom g && c.1.all (fun v => S.vg v == g)) || (S.region c g).isEmpty))
  else
    decide (t < S.NC) && (S.scope t).all (fun g => decide (g < S.NG)) &&
      (if S.pcode t = 3 then
        decide (S.scope t ≠ []) && decide (((S.params t).drop 2).length = (S.scope t).dropLast.length) &&
        allT ((S.scope t).dropLast.map (S.region c))
          (fun ti => !(S.inReg c ((S.scope t).getLastD 0) (fval (S.params t) ti)))
      else allF ((S.scope t).map (S.region c)) (evalP (S.pcode t) (S.params t)))

def CS.allOK (S : CS) (T : Tr) (B F : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => S.allOK T B F n && S.clauseOK (cl T B F n) (S.tag n)

/-! ### soundness of the clause check -/

theorem allF_sound : ∀ (Ls : List (List Int)) (p : List Int → Bool) (t : List Int),
    List.Forall₂ (fun u L => u ∈ L) t Ls → allF Ls p = true → p t = false
  | [], p, t, h, hc => by
    cases h; simpa [allF] using hc
  | L :: Ls, p, t, h, hc => by
    cases h with
    | cons hu ht =>
      rename_i u t'
      simp only [allF, List.all_eq_true] at hc
      exact allF_sound Ls (fun t => p (u :: t)) t' ht (hc u hu)

def CS.tau (S : CS) (x : Nat → Int) (v : Nat) : Bool := decide (S.val x (S.vg v) = S.vc v)

theorem CS.mem_region (S : CS) (x : Nat → Int) (c : List Nat × List Nat) (g : Nat)
    (hd : S.val x g ∈ S.dom g) (hf : ¬ SatC (S.tau x) c) : S.val x g ∈ S.region c g := by
  unfold SatC at hf
  push Not at hf
  obtain ⟨hp, hn⟩ := hf
  unfold CS.region
  rw [List.mem_filter]
  unfold CS.cond
  refine ⟨?_, ?_⟩
  · unfold CS.cand
    cases hfd : c.2.find? (fun v => S.vg v == g) with
    | none => exact hd
    | some v =>
      have hv := List.mem_of_find?_eq_some hfd
      have hg := List.find?_some hfd
      simp only [beq_iff_eq] at hg
      have := hn v hv
      have h2 : S.val x (S.vg v) = S.vc v := by simpa [CS.tau] using this
      rw [hg] at h2
      simp [h2]
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro v hv
    have := hp v hv
    simp only [CS.tau, decide_eq_true_eq] at this
    by_cases hg : S.vg v = g
    · subst hg; simp only [bne_iff_ne, ne_eq, Bool.or_eq_true]
      right; exact fun h => this (decide_eq_true h.symm)
    · simp [hg]
  · intro v hv
    have := hn v hv
    by_cases hg : S.vg v = g
    · subst hg
      have h2 : S.val x (S.vg v) = S.vc v := by simpa [CS.tau] using this
      simp [h2]
    · simp [hg]

theorem linsum_append (as : List Int) : ∀ (t : List Int) (u : Int), as.length = t.length →
    linsum as (t ++ [u]) = linsum as t := by
  induction as with
  | nil => intro t u _; cases t <;> simp [linsum]
  | cons a as ih =>
    intro t u h
    cases t with
    | nil => simp at h
    | cons t0 t =>
      simp only [List.cons_append, linsum]
      rw [ih t u (by simpa using h)]

theorem evalP_three (ps t : List Int) : evalP 3 ps t = (t.getLastD 0 == fval ps t) := by
  simp [evalP, fval]

theorem CS.clause_sound (S : CS) (x : Nat → Int) (hdom : ∀ g < S.NG, S.val x g ∈ S.dom g)
    (c : List Nat × List Nat) (t : Nat) (ht : 0 < t → t < S.NC → S.Holds x t)
    (hok : S.clauseOK c t = true) : SatC (S.tau x) c := by
  by_contra hf
  unfold CS.clauseOK at hok
  by_cases t0 : t = 0
  · simp only [t0, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq,
      List.all_eq_true] at hok
    obtain ⟨hlt, hfast | he⟩ := hok
    · obtain ⟨hm, hg⟩ := hfast
      have hd := hdom _ hlt
      rw [← hm, List.mem_map] at hd
      obtain ⟨v, hv, hvc⟩ := hd
      apply hf
      left
      refine ⟨v, hv, ?_⟩
      simp only [CS.tau, decide_eq_true_eq]
      rw [hg v hv, hvc]
    · have := S.mem_region x c _ (hdom _ hlt) hf
      rw [he] at this
      simp at this
  · simp only [t0, ↓reduceIte] at hok
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨htn, hlt⟩, ha⟩ := hok
    have hmem : ∀ g ∈ S.scope t, S.val x g ∈ S.region c g :=
      fun g hg => S.mem_region x c g (hdom g (hlt g hg)) hf
    have h2 := ht (Nat.pos_of_ne_zero t0) htn
    unfold CS.Holds at h2
    by_cases p3 : S.pcode t = 3
    · simp only [p3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ha
      obtain ⟨⟨hne, hlen⟩, hall⟩ := ha
      set sc := S.scope t with hsc
      have hsplit : sc = sc.dropLast ++ [sc.getLastD 0] := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
        exact (List.dropLast_append_getLast hne).symm
      have hF : List.Forall₂ (fun u L => u ∈ L) (sc.dropLast.map (S.val x)) (sc.dropLast.map (S.region c)) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        apply List.forall₂_same.mpr
        intro g hg
        exact hmem g (List.dropLast_subset _ hg)
      have h3 := allT_sound _ _ _ hF hall
      have hlm : sc.getLastD 0 ∈ sc := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
        exact List.getLast_mem hne
      have hout := hmem _ hlm
      rw [p3, evalP_three] at h2
      rw [hsplit, List.map_append, List.map_singleton, List.getLastD_concat] at h2
      have hf2 : fval (S.params t) (sc.dropLast.map (S.val x) ++ [S.val x (sc.getLastD 0)]) =
          fval (S.params t) (sc.dropLast.map (S.val x)) := by
        unfold fval
        rw [linsum_append _ _ _ (by rw [hlen, List.length_map])]
      rw [hf2, beq_iff_eq] at h2
      rw [h2] at hout
      have hin : S.inReg c (sc.getLastD 0) (fval (S.params t) (sc.dropLast.map (S.val x))) = true := by
        unfold CS.region at hout
        rw [List.mem_filter] at hout
        unfold CS.inReg
        simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq]
        exact hout
      rw [hin] at h3
      exact Bool.false_ne_true h3
    · simp only [p3, ↓reduceIte] at ha
      have hF : List.Forall₂ (fun u L => u ∈ L) ((S.scope t).map (S.val x))
          ((S.scope t).map (S.region c)) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        apply List.forall₂_same.mpr
        intro g hg
        exact hmem g hg
      have h1 := allF_sound _ _ _ hF ha
      rw [h1] at h2
      exact Bool.false_ne_true h2

theorem CS.allOK_sound (S : CS) (T : Tr) (B F : Nat) (x : Nat → Int)
    (hdom : ∀ g < S.NG, S.val x g ∈ S.dom g) (hcon : ∀ k, 0 < k → k < S.NC → S.Holds x k) :
    ∀ n, S.allOK T B F n = true → ∀ i < n, SatC (S.tau x) (cl T B F i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [CS.allOK, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact S.allOK_sound T B F x hdom hcon n h.1 i hi
    · subst hi; exact S.clause_sound x hdom _ _ (hcon _) h.2

/-- the CSP certificate: domain facts + constraint facts + clause check + RUP check ⇒ False -/
theorem CS.unsat (S : CS) (T : Tr) (B F B2 Fh k0 n e : Nat) (x : Nat → Int)
    (hdom : ∀ g < S.NG, S.val x g ∈ S.dom g) (hcon : ∀ k, 0 < k → k < S.NC → S.Holds x k)
    (hok : S.allOK T B F k0 = true) (hchk : check T B F B2 Fh k0 n e = true) : False :=
  unsat_of_check T B F B2 Fh k0 n e hchk ⟨S.tau x, S.allOK_sound T B F x hdom hcon k0 hok⟩

/-! ### linear forms: identity check -/

def coefOf (m : Nat) : List (Int × Nat) → Int
  | [] => 0
  | (c, m') :: r => (if m' = m then c else 0) + coefOf m r

def eqLinSlow (l1 l2 : Lin) : Bool :=
  (l1.1 ++ l2.1).all (fun p => coefOf p.2 l1.1 == coefOf p.2 l2.1) && l1.2 == l2.2

/-- identity of linear forms: syntactic equality (fast path, O(n)) or equal coefficients (O(n²)) -/
def eqLin (l1 l2 : Lin) : Bool := (l1 == l2) || eqLinSlow l1 l2

theorem evalTs_sum (x : Nat → Int) (S : Finset Nat) : ∀ ts : List (Int × Nat),
    (∀ p ∈ ts, p.2 ∈ S) → evalTs x ts = ∑ m ∈ S, coefOf m ts * x m
  | [], _ => by simp [evalTs, coefOf]
  | (c, m') :: r, h => by
    have hm : m' ∈ S := h _ List.mem_cons_self
    have ih := evalTs_sum x S r (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [evalTs, coefOf, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, hm, if_true, ih]

theorem eqLinSlow_sound (x : Nat → Int) (l1 l2 : Lin) (h : eqLinSlow l1 l2 = true) :
    evalL x l1 = evalL x l2 := by
  simp only [eqLinSlow, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  let S : Finset Nat := ((l1.1 ++ l2.1).map Prod.snd).toFinset
  have hS : ∀ p ∈ l1.1 ++ l2.1, p.2 ∈ S := fun p hp => by
    simp only [S, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩
  unfold evalL
  rw [evalTs_sum x S l1.1 (fun p hp => hS p (List.mem_append_left _ hp)),
    evalTs_sum x S l2.1 (fun p hp => hS p (List.mem_append_right _ hp)), h2]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  simp only [S, List.mem_toFinset, List.mem_map] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  rw [h1 p hp]

theorem eqLin_sound (x : Nat → Int) (l1 l2 : Lin) (h : eqLin l1 l2 = true) :
    evalL x l1 = evalL x l2 := by
  unfold eqLin at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [beq_iff_eq] at h; rw [h]
  · exact eqLinSlow_sound x l1 l2 h

def scaleL (a : Int) (l : Lin) : Lin := (l.1.map (fun p => (a * p.1, p.2)), a * l.2)
def addL (l1 l2 : Lin) : Lin := (l1.1 ++ l2.1, l1.2 + l2.2)

theorem evalTs_append (x : Nat → Int) : ∀ a b : List (Int × Nat),
    evalTs x (a ++ b) = evalTs x a + evalTs x b
  | [], b => by simp [evalTs]
  | (c, m) :: r, b => by simp only [List.cons_append, evalTs, evalTs_append x r b]; ring

theorem evalTs_scale (x : Nat → Int) (a : Int) : ∀ ts : List (Int × Nat),
    evalTs x (ts.map (fun p => (a * p.1, p.2))) = a * evalTs x ts
  | [] => by simp [evalTs]
  | (c, m) :: r => by simp only [List.map, evalTs, evalTs_scale x a r]; ring

/-- `Σ aᵢ lᵢ + b` -/
def comb : List Int → List Lin → Int → Lin
  | a :: as, l :: ls, b => addL (scaleL a l) (comb as ls b)
  | _, _, b => ([], b)

theorem evalL_comb (x : Nat → Int) : ∀ (as : List Int) (ls : List Lin) (b : Int),
    evalL x (comb as ls b) = linsum as (ls.map (evalL x)) + b
  | a :: as, l :: ls, b => by
    simp only [comb, addL, scaleL, evalL, evalTs_append, evalTs_scale, List.map, linsum]
    have := evalL_comb x as ls b
    simp only [evalL] at this
    linear_combination this
  | [], _, b => by simp [comb, evalL, evalTs, linsum]
  | _ :: _, [], b => by simp [comb, evalL, evalTs, linsum]

/-! ### definitional constraints (kind 0, pcode 3) -/

/-- ins ++ [out], params `[b, q, a…]`, |a| = |ins|, out's form = Σ aᵢ·insᵢ + b, mod compatible -/
def CS.defOK (S : CS) (k : Nat) : Bool :=
  let sc := S.scope k
  let ps := S.params k
  let ins := sc.dropLast
  let out := sc.getLastD 0
  let q := ps.getD 1 0
  S.pcode k == 3 && decide (sc ≠ []) && decide ((ps.drop 2).length = ins.length) && decide (0 ≤ q) &&
    decide ((S.desc out).2 = q.toNat) &&
    ins.all (fun g => (S.desc g).2 == 0 || decide (((S.desc g).2 : Int) = q)) &&
    eqLin (S.desc out).1 (comb (ps.drop 2) (ins.map (fun g => (S.desc g).1)) (ps.headD 0))

theorem linsum_emod (q : Int) : ∀ (as t t' : List Int), List.Forall₂ (fun u v => u % q = v % q) t t' →
    (linsum as t) % q = (linsum as t') % q
  | [], _, _, _ => by simp [linsum]
  | a :: as, [], [], _ => by simp [linsum]
  | a :: as, u :: t, v :: t', h => by
    cases h with
    | cons huv ht =>
      simp only [linsum]
      rw [Int.add_emod, Int.mul_emod, huv, ← Int.mul_emod, linsum_emod q as t t' ht, ← Int.add_emod]

theorem CS.def_holds (S : CS) (x : Nat → Int) (k : Nat) (h : S.defOK k = true) : S.Holds x k := by
  simp only [CS.defOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hpc, hne⟩, hlen⟩, hq0⟩, hqo⟩, hins⟩, hlin⟩ := h
  unfold CS.Holds evalP
  rw [hpc]
  simp only [show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, if_false, if_true]
  set sc := S.scope k with hsc
  set ps := S.params k
  have hsplit : sc = sc.dropLast ++ [sc.getLastD 0] := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact (List.dropLast_append_getLast hne).symm
  have hlast : (sc.map (S.val x)).getLastD 0 = S.val x (sc.getLastD 0) := by
    conv_lhs => rw [hsplit]
    simp
  rw [hlast]
  have hls : linsum (ps.drop 2) (sc.map (S.val x)) = linsum (ps.drop 2) (sc.dropLast.map (S.val x)) := by
    conv_lhs => rw [hsplit]
    rw [List.map_append, List.map_singleton]
    exact linsum_append _ _ _ (by rw [hlen, List.length_map])
  rw [hls]
  have hout := eqLin_sound x _ _ hlin
  rw [evalL_comb, List.map_map] at hout
  simp only [beq_iff_eq]
  unfold CS.val evalD
  by_cases hq : ps.getD 1 0 = 0
  · rw [hq] at hqo
    simp only [hq, if_true]
    have hz : ∀ g ∈ sc.dropLast, (S.desc g).2 = 0 := by
      intro g hg
      rcases hins g hg with h1 | h1
      · exact h1
      · rw [hq] at h1; exact_mod_cast h1
    have hm : sc.dropLast.map (fun g => evalD x (S.desc g)) =
        sc.dropLast.map (evalL x ∘ fun g => (S.desc g).1) := by
      apply List.map_congr_left
      intro g hg
      simp [evalD, hz g hg]
    simp only [show (S.desc (sc.getLastD 0)).2 = 0 by simpa using hqo, if_true]
    rw [hout]
    simp only [evalD] at hm
    rw [hm]
  · have hqpos : (S.desc (sc.getLastD 0)).2 ≠ 0 := by omega
    simp only [hq, if_false, hqpos]
    have hqc : (((S.desc (sc.getLastD 0)).2 : Nat) : Int) = ps.getD 1 0 := by omega
    rw [hqc, hout, Int.add_emod (linsum _ _), Int.add_emod (linsum _ _)]
    congr 2
    apply linsum_emod
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro g hg
    simp only [Function.comp, evalD]
    rcases hins g hg with h1 | h1
    · simp [h1]
    · have : (S.desc g).2 ≠ 0 := by omega
      simp only [this, if_false]
      rw [show ((S.desc g).2 : Int) = ps.getD 1 0 from h1, Int.emod_emod]

/-! ### fact-backed constraints (kind 1) and domains -/

/-- a fact: forms with moduli `lins`, predicate `(pcode, params)`; `FactHolds` is what the statement
glue proves -/
abbrev Fact := List (Lin × Nat) × Int × List Int

def FactHolds (x : Nat → Int) (f : Fact) : Prop := evalP f.2.1 f.2.2 (f.1.map (evalD x)) = true

def eqLins : List (Lin × Nat) → List (Lin × Nat) → Bool
  | a :: as, b :: bs => eqLin a.1 b.1 && a.2 == b.2 && eqLins as bs
  | [], [] => true
  | _, _ => false

theorem eqLins_sound (x : Nat → Int) : ∀ as bs, eqLins as bs = true → as.map (evalD x) = bs.map (evalD x)
  | a :: as, b :: bs, h => by
    simp only [eqLins, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [List.map_cons, evalD, eqLin_sound x a.1 b.1 h1, h2, eqLins_sound x as bs h3]
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqLins] at h
  | _ :: _, [], h => by simp [eqLins] at h

def CS.factOK (S : CS) (facts : Nat → Fact) (k : Nat) : Bool :=
  let f := facts (S.fact k)
  S.pcode k == f.2.1 && S.params k == f.2.2 && eqLins ((S.scope k).map S.desc) f.1

theorem CS.fact_holds (S : CS) (x : Nat → Int) (facts : Nat → Fact) (k : Nat)
    (hf : FactHolds x (facts (S.fact k))) (h : S.factOK facts k = true) : S.Holds x k := by
  simp only [CS.factOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  have e := eqLins_sound x _ _ h4
  rw [List.map_map] at e
  unfold CS.Holds; unfold FactHolds at hf
  rw [← h1, ← h2, ← e] at hf
  exact hf

def CS.conOK (S : CS) (facts : Nat → Fact) (nf k : Nat) : Bool :=
  if S.kind k = 0 then S.defOK k else decide (S.fact k < nf) && S.factOK facts k

def CS.consOK (S : CS) (facts : Nat → Fact) (nf : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => S.consOK facts nf n && S.conOK facts nf n

theorem CS.consOK_holds (S : CS) (x : Nat → Int) (facts : Nat → Fact) (nf : Nat)
    (hfs : ∀ i < nf, FactHolds x (facts i)) :
    ∀ n, S.consOK facts nf n = true → ∀ k < n, S.Holds x k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [CS.consOK, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact S.consOK_holds x facts nf hfs n h.1 k hk
    · subst hk
      have h2 := h.2
      unfold CS.conOK at h2
      by_cases h0 : S.kind k = 0
      · simp only [h0, ↓reduceIte] at h2; exact S.def_holds x k h2
      · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
        exact S.fact_holds x facts k (hfs _ h2.1) h2.2

def rangeI (n : Nat) : List Int := (List.range n).map Int.ofNat

theorem mem_rangeI (n : Nat) (k : Int) (h0 : 0 ≤ k) (h1 : k < n) : k ∈ rangeI n := by
  unfold rangeI
  rw [List.mem_map]
  exact ⟨k.toNat, List.mem_range.mpr (by omega), by simp; omega⟩

/-- domain of group `g`: (a) `% q` with domain `0 … q-1`, (b) member fact on `[g]` with params = domain,
(c) definitional constraint with out `g`, inputs `< g`, image of the input domains inside the domain -/
def CS.domOK (S : CS) (g : Nat) : Bool :=
  let k := S.defk g
  (decide (0 < (S.desc g).2) && S.dom g == rangeI (S.desc g).2) ||
  (decide (k < S.NC) && decide (S.kind k ≠ 0) && S.pcode k == 1 && S.scope k == [g] && S.params k == S.dom g) ||
  (decide (k < S.NC) && decide (S.kind k = 0) && S.pcode k == 3 && (S.scope k).getLastD 0 == g &&
    decide ((S.scope k) ≠ []) && (S.scope k).dropLast.all (fun i => decide (i < g)) &&
    decide (((S.params k).drop 2).length = (S.scope k).dropLast.length) &&
    allT ((S.scope k).dropLast.map S.dom)
      (fun t => (S.dom g).elem (let y := linsum ((S.params k).drop 2) t + (S.params k).headD 0
                                let q := (S.params k).getD 1 0
                                if q = 0 then y else y % q)))

def CS.domsOK (S : CS) : Nat → Bool
  | 0 => true
  | n + 1 => S.domsOK n && S.domOK n

theorem CS.dom_of (S : CS) (x : Nat → Int) (hcon : ∀ k < S.NC, S.Holds x k)
    (hd : ∀ g < S.NG, S.domOK g = true) : ∀ g < S.NG, S.val x g ∈ S.dom g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    have h := hd g hg
    unfold CS.domOK at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ((⟨hq, hdom⟩ | ⟨⟨⟨⟨hk, hkind⟩, hpc⟩, hsc⟩, hps⟩) | h)
    · rw [hdom]
      unfold CS.val evalD
      have hq0 : (S.desc g).2 ≠ 0 := by omega
      simp only [hq0, ↓reduceIte]
      exact mem_rangeI _ _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
    · have hh := hcon _ hk
      unfold CS.Holds evalP at hh
      rw [hpc, hsc, hps] at hh
      simpa using hh
    · obtain ⟨⟨⟨⟨⟨⟨⟨hk, hkind⟩, hpc⟩, hlast⟩, hne⟩, hlt⟩, hlen⟩, hall2⟩ := h
      set k := S.defk g
      have hh := hcon k hk
      unfold CS.Holds evalP at hh
      rw [hpc] at hh
      simp only [show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceIte, beq_iff_eq] at hh
      have hsplit : S.scope k = (S.scope k).dropLast ++ [(S.scope k).getLastD 0] := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]
        exact (List.dropLast_append_getLast hne).symm
      rw [hsplit, List.map_append, List.map_singleton, List.getLastD_concat, hlast] at hh
      have hF : List.Forall₂ (fun u L => u ∈ L) ((S.scope k).dropLast.map (S.val x))
          ((S.scope k).dropLast.map S.dom) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        apply List.forall₂_same.mpr
        intro i hi
        simp only [List.all_eq_true, decide_eq_true_eq] at hlt
        exact ih i (hlt i hi) (by have := hlt i hi; omega)
      have := allT_sound _ _ _ hF hall2
      simp only [List.elem_eq_mem, decide_eq_true_eq] at this
      rw [linsum_append _ _ _ (by rw [hlen, List.length_map])] at hh
      unfold CS.val at hh ⊢
      rw [hh]
      exact this

/-! ### range checks (kernel recursion depth: pieces of ≤ ~1000) and the final refutation -/

def rangeOK (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => p i && rangeOK p (i + 1) n

theorem rangeOK_sound (p : Nat → Bool) : ∀ n i, rangeOK p i n = true → ∀ j, i ≤ j → j < i + n → p j = true
  | 0, i, _, j, h1, h2 => absurd h2 (by omega)
  | n + 1, i, h, j, h1, h2 => by
    simp only [rangeOK, Bool.and_eq_true] at h
    by_cases hj : j = i
    · subst hj; exact h.1
    · exact rangeOK_sound p n (i + 1) h.2 j (by omega) (by omega)

theorem rangeOK_join (p : Nat → Bool) : ∀ (a b n i j : Nat), a + b = n → i + a = j →
    rangeOK p i a = true → rangeOK p j b = true → rangeOK p i n = true
  | 0, b, n, i, j, hn, hj, _, h2 => by
    simp only [Nat.zero_add] at hn; simp only [Nat.add_zero] at hj; subst hn hj; exact h2
  | a + 1, b, n, i, j, hn, hj, h1, h2 => by
    simp only [rangeOK, Bool.and_eq_true] at h1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨a + b, by omega⟩
    simp only [rangeOK, Bool.and_eq_true]
    exact ⟨h1.1, rangeOK_join p a b n' (i + 1) j (by omega) (by omega) h1.2 h2⟩

theorem CS.refute (S : CS) (T : Tr) (B F B2 Fh k0 n e : Nat) (x : Nat → Int) (facts : Nat → Fact)
    (nf : Nat) (hfs : ∀ i < nf, FactHolds x (facts i))
    (hc : ∀ k < S.NC, S.conOK facts nf k = true) (hd : ∀ g < S.NG, S.domOK g = true)
    (hok : ∀ i < k0, S.clauseOK (cl T B F i) (S.tag i) = true)
    (hchk : check T B F B2 Fh k0 n e = true) : False := by
  have hcon : ∀ k < S.NC, S.Holds x k := fun k hk => by
    have h := hc k hk
    unfold CS.conOK at h
    by_cases h0 : S.kind k = 0
    · simp only [h0, ↓reduceIte] at h; exact S.def_holds x k h
    · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      exact S.fact_holds x facts k (hfs _ h.1) h.2
  have hdom := S.dom_of x hcon hd
  exact unsat_of_check T B F B2 Fh k0 n e hchk
    ⟨S.tau x, fun i hi => S.clause_sound x hdom _ _ (fun _ hk => hcon _ hk) (hok i hi)⟩

end

end Rup

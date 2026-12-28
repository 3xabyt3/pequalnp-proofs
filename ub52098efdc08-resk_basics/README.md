# resk_basics: Lean 4 + Mathlib lemmas for Res(k) (PEqualNP.Defs.ProofComplexityResK)
For the WPHP Res(polylog) tree (41242e2daff2: composition e040211dd378, base f85886ff9995, induction step b52098efdc08).
Header of every file: import Mathlib, PEqualNP.Defs.ProofComplexity, PEqualNP.Defs.ProofComplexityResK. Each file compiles on its own
(seconds); namespace W2ResK. Derivations are lists, newest line first.
- ResKBasics.lean: tail, mono_k, mono_F; Ext k F π σ B (σ extends π within B lines): refl, trans, mono, weak, empty.
- ResKSound.lean: sound (an assignment satisfying all axioms satisfies every derived line), no_empty.
- ResKLift.lean: width (all derived terms have <= k literals); lift N (join a fixed line N to every line; length <= 2|π|).
- ResKRestrict.lean: restrict p (set literal p true: derivation from the restricted non-true axioms; length <= 2|π|).
- ResKElimChain.lean: elim_chain (C.image f by C.card and-eliminations, f T a nonempty part of T).
- ResKCase.lean: subst_axioms, restr_axiom, case_split (refutations of F|p and F|not p give one of F, length <= 2(W+3)(L1+L2)+1).
  Note: tautologies are not derivable from nothing in this system; use restriction for assumptions.
- ResKCopy.lean / ResKCopyCall.lean: copy instance (copies (i,c) of pigeons, holes S moved to f a c); copy_call: one call of a
  solve-shaped hypothesis on the copy instance derives W = terms of B-pigeons outside S (ratio |B|/|S| >= P/2^t).
- ResKDistrib.lean: distrib (from C ∋ T and D, a line inside C.erase T ∪ {T ∪ U | U ∈ D} in D.card and-intros).
- ResKComp.lean: compA (self-composition, holes read as pigeons via injective g), comp_hole, comp_width (width doubles).
- ResKI0.lean: I0 (hole-halving composition: terms outside H0 rerouted through reserve pigeons) and I0_hole.
- RatioArith.lean: ratio_load (t <= l, h > 2^t: 2^(4l) <= (2^(4l-t)-1) h, the load arithmetic of the ratio obstruction).

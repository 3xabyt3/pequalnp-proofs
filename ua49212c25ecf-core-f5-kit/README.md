# R_F5(perm_5) CORE kit (zero branch: M0(0,0) = M1(1,1) = M2(2,2) = 0, at most one zero per cell, sum identity over ZMod 5)

What it computes (all exact; numbers are for the 220 block classes of the core and their 36 orbit representatives):
- `count_permrank_f5_core_orbits.py c01.txt` : orbits of the block classes (B2 B3, 3x3 blocks on rows/cols 2..4, torus-canonical)
  under the order-8 stabiliser of the zero (2,2) (rows (3 4), cols (3 4), transpose; odd swaps carry the row-0 sign).
  220 classes -> 36 orbits. With S1 data (`CLS:S1` arguments) it checks S1 counts are orbit-constant and counts pairs
  (1,270,656 -> 205,217 ordered, 103,747 unordered using the 0<->1 symmetry).
- `enum_permrank_f5_core_s1_joint.c.txt` (rename to .c; gcc -O2): first-coset (s(0) = 0) classification per class: term-1 block B1 + rank-1
  X1, X2, X3 (X_k[r][c] = A_k(r,1) A_k(1,c)), joint per-cell backtrack with forward checking.
  `./a.out 2000000 < c01.txt > s1all.txt` : 14,448 solutions (2,277 on the reps `c01_reps.txt`), 39.2 M nodes, ~50 s.
- `enum_permrank_f5_core_s1_lin9.c.txt` (rename to .c; gcc -O2): the same classification by LEMMA LIN9: per B1 each cell's two equations give
  a line (X1,X2,X3) = base + t dir; for every 2x2 minor a combination lam orthogonal to the two quadratic coefficient
  vectors makes the rank-1 conditions affine in the 9 t's; solve, then check candidates. Reps: 65% of B1 die linearly,
  2.89 M candidates, 2,277 solutions, per-B1 counts cross-checked against a DFS.
- `check_permrank_f5_core_dprop.py` (run where c01.txt, s1all.txt, core_orbits.txt are): second stage (pairs of S1 solutions,
  36 linear equations c0 Pi0[u] + c1 Pi1[v] = h); certificate-free propagation kills 204,332 of the 205,217 rep pairs.
- `DProp.lean` (import Mathlib only): the propagation checker over ZMod 5 and its soundness theorem `no_solution`
  (dead propagation => no solution of the equation list); `decide +kernel` checks ~1 ms per pair.
- `emit_drows_bench.py K OUT.lean N` (DProp.lean, c01.txt, s1all.txt in the same folder): Lean file proving the D layer of class K by per-S1-row decide +kernel; largest rep (168 sols, 28,224 pairs) 571 s.
- `emit_drows_bench_ord.py K OUT.lean N`: same with the D perms ordered by one-equation kill frequency (99.3% of class-3 pairs die on one equation with both term-0/1 coefficients 0): largest rep D layer 308 s, 7.4 GB.
Inputs: `c01.txt` (220 classes), `c01_reps.txt` (36 reps), `core_orbits.txt` (orbit lists, `B2:B3:S1count` per class).

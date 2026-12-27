# product_rank_sign_z3

Least-squares search for sgn on S_5 as a sum of product functions f_k(s) = prod_j A_k[j, s(j)] over C
(perm_5 as a sum of Hadamard-masked 5x5 determinants), restricted to the class symmetric under the 3-cycle
(1 2 3) acting on rows and columns together: one orbit A, PAP^T, P^2AP^-2 plus K invariant matrices.

Command: `python3 -I fit_product_rank_sign_z3.py --inv K [--zero00] --starts N --seed S`
(--zero00 forces entry (0,0) of the first invariant matrix to 0). Needs numpy and scipy; no Lean.

Calibration: with 6 terms (--inv 3) exact identities are found in about 15% of starts within 2 minutes.
Floors: 4 terms 3.9889, 4 terms with --zero00 4.0801, 5 terms 0.9369 (residual 2-norm over the 120 permutations).

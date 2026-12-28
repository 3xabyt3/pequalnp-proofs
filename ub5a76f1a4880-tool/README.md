# R_K(5) Laplace-layer piece with a 3-term product dependency: exact F_p CNF + complex fit

What it computes (no Lean header; these are search tools, not proofs):
- `encode_permrank_laplace_vdep_cnf.py p a0 a1 out.cnf [--vdep 1,3,4] [--cols 0,2] [--l1] [--decode solver.out]`:
  exact DIMACS CNF over F_p (p odd prime) of: 4 terms, row 0 = 1, row 1 = d_j zero-free with d_a0 = -d_a1, rows 2..4 = T t i j
  zero-free with T t i (i+2) = 1, the 120 equations sum_t d_{s1}(t) prod_i T t i s(i+2) = sgn s; --vdep: v = (1,v1,v2,0), v1,v2 != 0,
  kills the 6 product vectors of terms 0..2 on the given columns; --cols: keep only equations with s(1) in those columns (core);
  --l1: at most 2 terms have T t k a0 = T t k a1 for each k. Entries are discrete logs (one-hot). A model is a counterexample over F_p;
  --decode re-checks every equation from a solver output (`v ...` lines).
- `ext_core.py decoded.json`: for a decoded core model, solves the remaining linear equations for w_j (j = 1, 3, 4) by brute force over F_p.
- `fit_permrank_laplace_vdep_complex.py a0 a1 seeds maxsec [--vdep 1,3,4]`: complex Levenberg-Marquardt fit of the same system (heuristic).

Example: `python3 encode_permrank_laplace_vdep_cnf.py 5 0 2 core5.cnf --vdep 1,3,4 --cols 0,2 --l1 && cadical core5.cnf > core5.out &&
python3 encode_permrank_laplace_vdep_cnf.py 5 0 2 /dev/null --vdep 1,3,4 --cols 0,2 --l1 --decode core5.out` (SAT in seconds, 0 violations).
Needs python3, a DIMACS SAT solver (cadical), numpy + scipy for the fit.

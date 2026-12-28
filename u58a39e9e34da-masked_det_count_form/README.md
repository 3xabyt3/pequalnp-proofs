# masked_det_count_form: sgn on S_n as sums of two-valued product terms (masked determinants, s = 2)

Setting: sgn(sigma) = sum_u c_u * prod_i V_u(sigma i, i) with every V_u taking at most two values. Every such term is
c * lam^|sigma cap B| (B = cells holding the second value, 0^0 = 1), the COUNT FORM. R_2(n) = least number of terms;
m(n) = least number of masks B_w with sgn = sum_w G_w(|sigma cap B_w|), G_w arbitrary; m(n) <= R_2(n) <= (n+1) m(n).
Results: m(3) = 1, m(4) = 3, R_2(4) = 4: >= 4 by the complete search below, <= 4 by sgn_4 = (1/2)(x1 + x2 - x3 - x4), x_w = (-1)^|sigma cap B_w|, B1 = 0011 0101 0000 1001, B2 = 0000 1010 1100 0110, B3 = 1011 0100 1101 0010, B4 = 0101 0110 1100 0000 (row-major, row = sigma(i), column = i).

Files (Python 3 + numpy/scipy/sympy/python-sat; C with gcc -O2 -lm):
- r24split.c: stage 1 for R_2(4) >= 4. Each term is a function of the level k_B(sigma); enumerates level partitions of S_4
  (17,474) and first-term orbit representatives (59, under sigma -> a sigma b and inversion); for each triple of partitions
  tests the additive relaxation sgn = h1(k1) + h2(k2) + h3(k3) exactly (separation filter + rank mod 2^61-1).
  `./r24split R0 R1 [B0 B1]` = orbit ordinals [R0,R1) x second-term partitions [B0,B1); prints `LIN m1 m2 m3 P a b c` and DONE.
  All 59 reps give 90,056 LIN lines.
- fastexp.py + expcheck.py: stage 2. `python3 fastexp.py LINFILE START END` expands every LIN triple into all level labelings
  and decides exactly (sympy resultants; Groebner basis per chart in expcheck.py, charts (a,b) = (1,t) or (0,1) per term)
  whether c_u * lam_u^k_u terms solve it over the algebraic closure. Prints SOLVABLE lines and a summary
  `lines ... groebner-solvable N`. On all 90,056 lines: 0 solvable => no 3-term two-valued rep of sgn on S_4.
  Run with the working directory = this folder (expcheck is imported from it).
- oneB4.py n: masks B with sgn a function of |sigma cap B| (n=3: 12; n=4: none; cell fixing => none for n >= 4).
- search_count_form_masks.py n q: annealing over q masks, distance of sgn to the span of level indicators, exact re-check.
- solve_count_form_separation.py n q: exact SAT of the separation relaxation (every even/odd pair split by some mask count).
- fit_two_valued_product_terms.py n r: annealing over masks + variable projection in (c, lam) for r-term reps (heuristic).
- search_count_form_masks.py --pm: sign-type terms only (R_pm(n) search).
- solve_parity_linear_forms.py n t S: exact XOR-SAT for t(n), fewest GF(2) linear forms of P_sigma fixing the parity (t(3)=t(4)=2); R_pm(n) <= 2^t(n).

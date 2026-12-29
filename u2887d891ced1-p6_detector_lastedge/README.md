# P6 tools: 6 x 6 GF(2) determinant representations of the compressed 3COL_5 function (rank-1 triangle branch)

Context: a 9x9 detector det(1 + sum x_e B_e) = [K5 restricted to x is 3-colourable] with a triangle of rank-1 edges compresses (sum over the 8 subsets of the
triangle = a bordered determinant) to P6: a 6x6 representation with rank <= 2 updates of D = sigma_6(7 edges off the triangle) + y_ad y_bd y_cd + y_ae y_be y_ce.
- make_triangle_compressed_target.py T OUT: writes D as a 2^7 truth table (T = comma list of the triangle's edge indices, order 01,02,03,04,12,13,14,23,24,34) and prints its monomials.
- check_p6_last_edge.c.txt (copy to .c; gcc -O2): given a representation M0 of the slice y_de = 0 (= p OR q) on stdin, tests EVERY rank <= 2 6x6 matrix for the edge de.
  hand_m0_porq.txt = a hand-made M0 (two 3x3 circulants coupled by entries (2,3), (5,0)). Usage: ./check < hand_m0_porq.txt
- convert_det_rep_model_to_m0.py DEC k: turns the --decode output of tools/lib/sat/encode_det_rep_target_cnf.py (A~ = diag(I_{6-k},0_k)) into the stdin format.
- check_star_rank1_lemma.py: numeric checks for the lemma "no P6 rep with all six star updates of rank 1" (principal-minor expansion; M1 forced to all-ones).
Results (12-29): 7 different M0 (hand + SAT models, coranks 1-3), none has a last edge. No Lean header (search tools).

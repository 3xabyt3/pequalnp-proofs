# Exact base pipeline for 9x9 GF(2) determinantal detectors of 3-colourability on K5 (complement form)

What it computes: in the complement form g(H) = det(C + sum_{e in H} B_e) = [H not inside a star of K5], with C = diag(0_k, I_{9-k})
(k = corank of C = 1 + sum of all edge matrices; default k = 3) and a fixed set of placed edge matrices (a "base"), it
1. lists ALL rank-2 matrices B_e for one new edge e meeting every condition H0 + e (H0 inside the base): `check_rank6_detector_edge_extension.c`
   (2-dim column space U enumerated once, second row vector exhaustive, first solved by Gaussian elimination; ~4 min per edge, one core);
2. joins the per-edge lists exactly (pairwise compatibility on all H with two new edges, then DFS with every higher H): `join_rank6_detector_edges.c`;
   output is every full detector on that base (DETECTOR lines) or none;
3. converts a complement-form detector back to the form det(1 + sum x_e B_e) = [3-colourable] and checks all 1024 inputs, ranks and the
   (B 0) 0 0 gauge: `verify_3col5_detector_from_complement.py`.

The C sources are stored as .c.txt (publishing keeps only text types): copy them to .c first.
Commands (edges indexed 0..9 = 01,02,03,04,12,13,14,23,24,34; matrices as 9 rows, each row a 9-bit integer, bit j = column j):
    cp check_rank6_detector_edge_extension.c.txt ext.c; cp join_rank6_detector_edges.c.txt join.c; gcc -O2 -o ext ext.c; gcc -O2 -o join join.c
    CORANK=3 ./ext <edge> 100000000 < base.txt > sol_<edge>.txt          # base.txt lines: "edge r0 ... r8"
    CORANK=3 ./join base.txt 7:sol_7.txt 8:sol_8.txt ... --max 5           # smallest lists first
    python3 verify_3col5_detector_from_complement.py full.txt --corank 3   # full.txt: all 10 edges
Inputs: a base of placed edges (normal form: B_02 = e1 e1^T, i.e. first row = 1, others 0). No Lean header (search tool only).
Results so far: three random 5-edge bases (two with k = 3, one with k = 1) have no completion.

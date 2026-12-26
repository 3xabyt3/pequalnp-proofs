# rowgroup_triplehit (Opus consult for w2, 2026-12-26, ff86fe9c0f41)
Pair-free ROW group certificate for AREA54 triple-hit pieces (A = {0,1,5,6,13,23} fixed, B, C closed hits through (0,2), {0,1} ⊆ H, W0 ⊆ W = cols A ∩ cols B ∩ cols C).
Data: cell weights y >= 0 on zeros outside A, row weights sigma_i; load(S) = sum over zero cells of S of (y_ij + sigma_i).
mu = max load over the W0 tail pool (closed, >= 2 rows, not a hit, misses rows {0,1} or no column in W0); beta = max load over hits ⊇ {0,1} with 2 and W0 in cols.
alpha_i = min_{W=0..48} F(W) + sigma_i W (F = ROW term with multiplicity <= 3, rowf.py). V = sum alpha + 24 sum sigma - 9 sum_{i in A} sigma_i + sum y - 2 beta - 11 mu.
14 >= sum_i f(W_i, Q_i) (rowK1, tools/lib/lean/rowproj_ag25) >= V, so V > 14 excludes every configuration with W ⊇ W0.
- scanW.py --sets "2,4,7,8,12;..." --budget 60 : LP per W0 (rowgroup_lib.py), writes rowgroup_W<W0>.npz
- verify_case.py rowgroup_W*.npz : EXACT re-check (integers at 1/10^6 over all 360,905 closed boxes, Fractions for alpha), no LP
- cover2.py : the 11 five-column W0 covering all 49 admissible W (2 ∈ W ⊆ cols A, |W| >= 6, 4|7, not 24&28)
ff86 results: V 14.707-18.955 on all 11 W0 (tables in work/scratch/w2/ff86/consult/rowgroup_W*.npz).
Copy the folder before running; scripts import siblings from their own folder; common.py reads the pair list from $TRIPLEHIT_PAIRS (default the ff86 pairs.json).
- verify_case_den.py: same with env DEN (ff86: all 11 tables EXACT > 14 at DEN=1000, min 14.509; DEN=200 fails one)
Inputs: blocks.bin = all 360,905 closed all-zero boxes of the 25x30 table (uint32 count, then per box uint32 row mask, uint32 column mask); pairs.json (optional, only for pair scans) = [[|D|, B rows, C rows, W cols, H rows], ...]. Header for any Lean use: Mathlib only (rowK1 from the row projection lemma file).

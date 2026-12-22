# Per-A weight tables for the AG(2,5) packing piece with two 5-row boxes A, B through point 8

Statement shape: for all 5-point closed sets A (through points 8 and 20, lines 2 and 9 avoiding A) and B (through 8, line 12
avoiding B) meeting only in 8, with H = the points avoiding every line that avoids 8, A and B (|H| = 5, H meets A, B only in 8)
and the (x, y, m), n conditions: integer weights p on the cells E left by the boxes of {0,1,5,6,13,23}, {2,3,5,6}, A, B, H with
total > 902000 and load <= 100000 on every closed box avoiding point 8.
Files (python3 + numpy + scipy; ag25.py builds the closed-box list on first use, cached in data/):
- `cases.py` -> cases.json: the 3775 (A, B, H) cases as row bitmasks (364 possible A, 3876 possible B, 354 A occur).
- `lpcase.py k1,k2`: packing LP of single cases (case 0: 9.94).
- `grouplp.py A=<mask> --save T.npy` (or a comma list of case indices): ONE table for all cases of a group: max sum p - t with
  every closed box avoiding 8 at load <= 1 and, per case, the p-mass on the A, B, H boxes <= t. Value > 9.02 needed.
  All 354 A pass except one (9.0031), whose 20 cases split into two tables (9.09, 9.12).
- `checktab.py all-done`: exact integer check of floor(99999.9 V): max closed-box load <= 100000, every case sum >= 902001.
  All 355 tables pass (min case sum 902315).
Lean (not included): a multi-table closure lemma over fully closed sets avoiding point 8 handles 97 tables in 689,300 search
nodes; case lists by decide over element tuples (A: 22 s; B per slice: 52 s); the A x B pair step needs a cheaper form.

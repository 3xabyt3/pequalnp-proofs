# Vacuity check for the '9 closed boxes + 3-row H through (2,18)' odd-walk pieces (AG(2,5) 25 x 30 table, mask 557122)

What it computes. In these pieces the hypotheses on the 9 closed boxes K (each area >= 34, 437 <= area sum <= 460, sum != 450,
at least 5 of area >= 48, and |G| <= 2 * area for every box) are probably contradictory: closed boxes of area >= 34 have areas
35, 36, 38, 39, 40, 42, 44, 45, 48, 49, 50 or 54, so the smallest area is at most 50 and |G| <= 100, while no 9 closed boxes
seem to leave fewer than 102 cells of E H uncovered. The scripts state that question exactly, per H.

Files (Python 3, stdlib only unless noted; run with python3 -I from this folder):
- encode_rect_cover_cnf.py: base CNF encoder (rectangle slots x[k,i] rows, y[k,j] columns, closed = maximal boxes).
- enc3.py GMAX OUT.cnf: slot 0 = H (3 rows, pin (2,18)), slots 1..9 = K (slots 1..5 area >= 48 shape bounds, 6..9 area >= 34),
  at most GMAX target cells outside H and K. enc4.py OUT.cnf: exact shape/area bits per K slot, sum(area - 34) <= 154,
  U[2t+1] -> every K area >= t+1 (env SUMCAP, NOG=1 to drop parts). enc5.py OUT.cnf: the plain cover with two more free
  boxes (12 slots) plus the area bits (env NOG=1, SUMMIN=131 for the 437 lower bound).
- enum_closed_branch_cubes.py MAP OUT.icnf --slot 0 --size 3 --pin 2,18: the 171 H cubes; pick_cubes.py ICNF MAP HFILE OUT picks
  the cubes of the H listed in HFILE ('2,a,b' per line).
- sanity3.py CNF MAP OUT: fixes H = {2,21,22} and a known 9-box selection (nine 6x9, 102 uncovered) as unit clauses:
  SAT for GMAX 102, UNSAT for GMAX 100 (checks the encoding with any SAT solver).
- solve_box_maxcover_cpsat.py (needs ortools): the same question as a CP-SAT model, e.g.
  --fixed '0,1,5,6,13,23;1,6,15,19;0,1,2' --K 9 --amin 34 --sum-lo 437 --sum-hi 460 --sum-ne 450 --nbig 5 --abig 48 --gfac 2
  --gmax 102 --time 400 --workers 8  -> RESULT INFEASIBLE (that H is vacuous) | FEASIBLE (boxes) | UNKNOWN.
Measured (10 cores, cube and conquer, 120 s per cube): every H root times out; whole-run estimates 45 h (plain 11-cover of
E H), 128 h (enc4), 282 h (enc5 + window), 1100 h (enc3). CP-SAT on H = {0,1,2}: UNKNOWN after 400 s on 8 workers.
Lean header assumed: none (these are search tools; a proof would need a separate certificate).

# point0_nondeficient: AG(2,5) deficit-balance pieces (n = 5 boxes through point 0) with a 3-point collinear box T

What it computes (exact Fractions unless noted; numpy floats only to screen extra-box projections):
- check_point0_nondeficient_cover.py: e = 2810 five-box configurations through 0 (box 0 contains points 0,1,2,3;
  shapes 10x4, 10x5 x3, 6x9) by DFS; F = 10108.46 s + 2000 Pi_00 with box T = {5,6,7} added to the projection;
  minimum number of box points outside H that pay the gap through the fee term 108.46 sum(1/|R_i cap H| - 1/|R_i|);
  non-deficient points (box-T bonus 516.2; cover-aware bound: the lines missing q that q's known boxes do not cover
  need extra boxes through q, a box with c columns has at most rho(c) = 20,16,13,11,10,8,7,6,6,5,4,4 rows);
  writes open5.pkl. Result: 180 -> 79 (box T) -> 74 of 79 closed.
- enum_extra_boxes_point.py: for the open configurations, enumerates the real closed boxes through q (translates of
  the boxes through 0) covering q's uncovered lines (1 or 2 extra boxes) and the minimum f(q). Result: all 180 close.
- tout_exact_dump.py (Fable's T-OUT lemma over all 240 placements of T): 41,580 / 43,200 pairs closed; dumps the
  1,620 open pairs to open_placements.pkl.
- enum_extra_boxes_placement.py / sample_open_placements.py: the extra-box step on one / a sample of open pairs
  (only points with at most 2 extra boxes are counted as rigorous; 3 extra boxes need a triple search).
Inputs: boxes0.txt (all 97,975 closed boxes through point 0, one "colmask rowmask" per line) from
paidplan_point0/enum_closed_boxes_point0.py; cfgs_case0.pkl (configuration dump). Run each script from a folder
holding these inputs: python3 -I <script> [args]. No Lean header (exploration only).

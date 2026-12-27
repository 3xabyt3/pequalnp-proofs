# layout101_cfree (w5 2026-12-27, 1c214e6f8e33 / 9599c59ba9f4 layout 101 thread3d side form)
C-FREE witness search for layout-101 'two products per colour' pieces. With the letters A, B and x, y fixed, each colour's
conditions are LINEAR in C_c, so colour c is dead iff some clean-word tensor a(w)(x)b(w) lies in the span of its wrong-word tensors.
- check_point_dead_colours.py DUMP L: exact per-colour wrong-span rank and clean tensors inside it (DUMP = lr3g-family verbose check dump; imports check_layout101_sideform_hyps.py from cwd).
- search_layout101_cfree_letters.py --start DUMP [--bud] --L 3 --secs S --seed N --out best.json: annealing over the integer fit parameters
  (N,u,v,a_c,b_c,h_c per side, pA 110 / pB 001 default, x, y), cost = sum of clean-in-span counts (mod 32749) + 40 x hyp penalties
  (det A(e,true) != 0, [--bud] det B(U) = 0 and rank 2, A blank visible after D c, side clauses 1-3). ~5 ms/eval at L 3.
- emit_cfree_point_dump.py best.json > dump.out: back to the dump format; then check_layout101_sideform_hyps.py dump.out (all non-word hyps incl. clause 4, K-clause).
- check_cfree_point_rank2c.py best.json: exact Fractions null space per colour + rank <= 2 member (impose C k = 0 or k^T C = 0 for random k) nonzero on every clean tensor; 'WITNESS-CANDIDATE' = all three colours have one (then build the full refutation).
Result 1c21 (12-27): from c0_s17 (dead 0/68/68) a 20 s run reached dead 0/0/68 with all non-word hyps OK and exact rank<=2 C for colours 0, 1.
Options added 12-27 05:1xZ: --graded (clean word in the span of wrong words of length <= 1/2/3 costs 4/2/1), --cmask M (count only colours in M: pair cores),
--cl4 (side clause-4 penalty; WITHOUT it found points may fail clause 4), --start point.json (restart from an --out file).
Results 1c21: every colour PAIR alive at L3 at an all-hyps singular-B(U) point ({0,1} 1 s, {0,2}, {1,2} via the control ctl14 + --bud --cl4); all three never: plateau at one dead colour (68 = all K_j clean words), same as B(U)-invertible controls.

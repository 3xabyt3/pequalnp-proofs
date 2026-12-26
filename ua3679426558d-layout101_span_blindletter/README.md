# layout101_span_blindletter (w5 2026-12-26, a3679426558d)
# tool: Lean lemmas (Mathlib only) for opposite screen pieces with a SPAN score (reads c S: ok w c <-> T w not in S,
#   T w = U w (x) Y w.reverse), on top of ../layout99_blind_blank/Layout99BlindBlank.lean (namespace L99BL; prepend it).
# in: hub statement; out: whole proof or in-file split piece.
# by: w5 2026-12-26
BlindLetterSpan.lean (namespace W5A367):
- IBL: LEFT INVISIBLE BLANK (run A x [N+] = run A x [N-]) + B blank toggle u' v'^T + det A(D i0) = 0 => False.
  Words [N+-, K j, D i0]: f_j = g_j A(D i0) A(K j) xi (g_j = v' . B(K j) B(D i0) ... right run) lie in Im A(D i0)
  but f_j in M_c (c != j), f_c not in M_c (M_c = {a : Z c a u'}) => det3 f != 0 (indep3). Needs NO other hypothesis.
- letter_first: blind LETTER c at x (run A x [D c] = run A x [K c]) + B(D c) = B(K c) + alpha beta^T: for c' != c,
  w' ok for c' <=> beta . run B y w'.reverse != 0 and run A xi w' (x) alpha not in S_c'  (the blank_first analogue, two colours).
- letter_plane: blind letter c + singular A(D i0): for a middle letter e with [e, D i0] wrong for both other colours, g_e A(D i0) A(e) xi = 0 (g_e = beta . right run); e.g. e = N- or K c.
- indep3, det3_mul, plane2 (a vector of the plane span(a,b) lying in both P1 (contains b, not a) and P2 (contains a, not b) is 0) helpers.
glue_blank_a3679426558d.lean (namespace W5A367G): span-form Sat proofs (mt a b = a (x) b in S), run_eq bridge
  (foldl mulVec = L99BL.run), and the hub statement of a3679426558d + extra hypothesis A(N+)x = A(N-)x closed by IBL
  (theorem childBlank). Compile: cat Layout99BlindBlank.lean BlindLetterSpan.lean glue_blank_*.lean > f.lean, then compile f.lean with Lean 4 + Mathlib (~1 min).
- skeleton_a3679426558d.lean: whole-theorem glue for a3679426558d: hub hyps -> hw (span Z), blank-blind case closed by IBL, blank-visible case reaches the blind letter's alpha beta toggle, then sorry (open core).

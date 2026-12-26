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
A1B1.lean (w5 12-26, 2d90f3b32875; append after BlindLetterSpan.lean; compiles, Mathlib only):
- W5A1.P0 (principle P: w' wrong for c' != 2 but a same-left-run copy wD ok for c' => beta . run B y w'.reverse = 0, case A(D2) = A(K2)),
  W5A1.A1 (case c = 2, A(D2) = A(K2): beta kills B(K2)y, B(K2)B(K1)y, B(K2)B(K2)y, i.e. g([K2]) = g([K2,K1]) = g([K2,K2]) = 0),
  W5A1.kill3 (phi killing three vectors with det3 != 0 is 0).
- W5B1.B1 (case c in {0,1}, A(D2) = A(K2) + mu v^T, cs the third colour: v . A(K2) xi = 0; words [D c] ++ [D2],[K2],[K2,D2],[K2,K2]).
- skeleton_2d90f3b32875.lean (w5 12-26; compile: cat Layout99BlindBlank.lean BlindLetterSpan.lean A1B1.lean skeleton_2d90f3b32875.lean): whole-theorem glue for the hub statement of
  2d90f3b32875 (= a3679426558d with x 0 = 0): blank-blind closed by IBL; blank visible: v.x != 0, case split on the blind colour c:
  c = 2 derives u + h2 a2 = 0, A(D2) = A(K2) and applies W5A1.A1; c = 0 / 1 apply W5B1.B1 (cs = 1 / 0). Three core `sorry`s remain. Compiles in ~1 min.
- A1B1.lean also has W5LI.det3_ne_of_li (LinearIndependent Z ![a,b,c] -> det3 a b c != 0, explicit relations, no field). The 2d90 skeleton's c = 2 branch now ends with
  hφ0 : nu'^T B(K2) = 0 (phi j = sum_i nu'_i B(K2) i j) from A1 + kill3 + the hub's LinearIndependent hyp.
- A1B1.lean also has W5LS.letter_self (blind colour c itself: w' wrong for c with beta.Y(w'^r) != 0 => run A xi w' in M_c = {a | Z c a alpha}); with letter_first's g != 0 this gives the M_c membership list (case c=2: A(K0)xi, A(K1)xi, A(X)A(K0)xi, ... in M_2).
- A1B1.lean also has W5A2.M2_mem (case c = 2: A(K j)xi and A(D0)A(K j)xi in M_2 for j = 0,1; so M_2 = V or M_2 = Im A(D0) = span(A(K0)xi, A(K1)xi)).

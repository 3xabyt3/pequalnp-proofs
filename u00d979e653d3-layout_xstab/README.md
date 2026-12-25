# layout_xstab (w5 2026-12-25, unit 00d979e653d3: opposite layout 101 SIS/SIS, both blanks visible)
Integer annealing of 3-wide opposite screen fits (copy of the layoutroute lr3g annealer) with the piece's extra
closed hypotheses as exact penalties, plus exact sympy checkers of every hypothesis of the piece.

Build: `gcc -O2 -o lr3x search_layout_xstab.c -lm`
Run:   `XSTAB=1 SCORE=p2 SCREEN_REV=1 ONLYC=<colour mask> SA=101 SB=101 ./lr3x <seed> <secs> 111 110 111 001 <maxlen>`
Env penalties (each violation costs DETW = 5):
- XSTAB=1: det A(K1) = 0, rank A(K1) = rank A(K1)^3 = 2 and adj(A(K1)) x = 0 (x in Im A(K1)^3), v.x != 0; det B(K1) = 0, v'.y != 0.
- KILLD=d: B(K_d) y outside Im B(K1) (rank B(K1) = 2); KILLD=9 uses B(N-) y instead (tests 'B(N-)y in Im B(K1)').
- WARM=<PARAMS file> WARMKEEP=0.9: each restart starts from that witness with a fraction WARMKEEP of the free entries kept (weak: the T0 schedule scrambles it; 00d979e653d3 warm runs best >= 40).
- GN=1: g^T B(N-) != 0 (g = left kernel of B(K1)). NINV=1|2: det A(N-) != 0 | det B(N-) != 0.
- NOPAR=d: A(K_d) x not parallel to A(N-) x and B(K_d) y not parallel to B(N-) y.
Output: lr3g lines (FOUND / NOTFOUND best=..., PARAMS line, independent re-check of the words only).
Checkers (python3 -I, sympy; read the last PARAMS line; A p = 110, B p = 001 hard-coded at the top):
- check_xstab_hyps.py FILE...: word failures per colour (<= 3), det patterns, visible blanks, x / y stability, Z values, kill failures.
- list_kill_failures.py FILE: kill failures grouped by (c, d) with examples.
- check_third_k.py FILE (name must contain pc<mask>_ / c<mask>_ / p01): for a pair fit, stability of K_d x, K_d y for the missing colour d.
Findings on 00d979e653d3: pairs {0,1}, {1,2} fit at length 3 with every closed hypothesis; pair {0,2} with x in Im A(K1)^3 never fitted in 9 annealing runs, YET an exact (0,2) witness with every hypothesis exists (Fable, rank-1 scores m_c g^T): annealing misses are search bias.
CAVEAT: XSTAB's 'adj(F)x = 0, rank F = rank F^3 = 2' is not exactly 'x in Im F^3' in all cases; re-check with check_xstab_hyps.py.

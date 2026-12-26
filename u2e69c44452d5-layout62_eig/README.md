# layout62_eig (w2 2026-12-25, ef7cb80314ec)
Layout-62 opposite screen (A r=211 p=200, B r=011 p=000) witness search with branch hypotheses as exact penalties.
- search_layout62_eig.c: w5's lr3g_h62 (HYP62=1: A(N)x=0, A(T)x!=A(N)x, det l!=0, r coplanar + pairwise non-parallel, heights) plus
  EIG=1 (N y || y, heights i=1,2 != 0, i=0 free), NZL0=1 (penalise A_X A(K0)x = 0 and N B_X y = 0 for X = t,T1,T2),
  INIT=<file with a PARAMS line> INITPERT=k (each restart starts from that point, k random +-1 moves).
  Build: gcc -O3 -march=native -o lr3g_eig search_layout62_eig.c -lm
  Run:   HYP62=1 EIG=1 [NZL0=1] [ONLYC=mask] ./lr3g_eig SEED SECS 211 200 011 000 MAXL
  NOTE: the 're-check ... violations' line counts score conditions only; the NOTFOUND best= value adds 5 per broken hypothesis.
- check_layout62_eig.py FILE MAXL [v]: exact re-check of a PARAMS file (every hypothesis + score conditions; v lists failing words).
- check_layout62_colour_span.py FILE MAXL c,c: per-colour exact (sympy) rank of bad-word tensors and clean words inside the bad span.
Both python scripts read check_layout62_eig.py from the current dir (exec): run them from a copy folder.
- search_layout62_tagpiece.c (w2 12-26, c00946d941ec): + HYPC=1 (tag (false,1,0,1) piece hypotheses incl. F/G P-word conditions), NOCOORD=1, FORBID=k. check_layout62_tagpiece.py FILE MAXL = independent exact check of the c00946d941ec statement (imports spanfit_lib.py / span0.py from its folder; span0.py also = exact per-colour span ranks on the linear stratum). Build: gcc -O3 -march=native -o lrc search_layout62_tagpiece.c -lm. Run: NOCOORD=1 HYPC=1 L3NB=1 ./lrc SEED SECS 211 200 011 000 MAXL
- check_layout62_fiber.py FILE MAXL (Fable 12-26): C-free fiber test, clean words killed by dirty words sharing a left or right run; EPEN=1 in search_layout62_tagpiece.c = Lemma E penalties.
- search_layout62_x110.c + check_layout62_x110.py (w5 12-26, 2e69c44452d5): HYP2E69=1 piece hyps (x=(1,1,0), y1!=0, A(n)x=0, rays A(K0)x || e0, B(Ki)y || e_i, B row cond) + exact checker. Found: colour pairs fit at L3, 3 colours fit at L2, L3 plateau 6 (colour-0 words K2.e.K0).

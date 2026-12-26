# layout101_onecolour (w2 2026-12-26)
One-colour test for opposite layout 101 SIS/SIS pieces with both blanks visible (A p = 110, B p = 001), case
Z_i(x, Gy) != 0 for a colour i != 1, where F = A(K1), G = B(K1) are singular with e2 != 0 and x in Im F.

search_layout_znz.c: integer simulated annealing of a 3-wide opposite screen fit (A, B letter matrices from rank-one
updates, x, y, two-product scores per colour), words of length <= MAXL with at most one blank, plus exact penalties:
  XSTAB=1 det A(K1) = 0, rank A(K1) = rank A(K1)^3 = 2, x in Im A(K1); det B(K1) = 0; visible blanks (XSTAB=2: x free)
  ZNZ=<colour mask>   Z_c(x, Gy) != 0          ZNZ2=<mask>  Z_c(x, G^2 y) != 0
  PIZ=<mask>          C_c(pi x, Gy) != 0, pi = projector onto Im F along ker F
  YOUT bitmask        1: rank G = 2 and y outside Im G; 2: e2(G) != 0; 4: Gy, G^2y independent (7 = all)
  KILL1=1             B(v reversed) y outside Im G for every word v clean for colour 0 or 2
  ORB=2|3             span{A(w)x : |w| <= 2} has dim <= 2 with x not parallel to Fx | dim 3
  NOBLANK=1, NOD=1, DROPL=<mask of letters e: 0 N-, 1 N+, 2 K0, 3 D0, 4 K1, 5 D1, 6 K2, 7 D2>  restrict the word set
Build: gcc -O2 -o lr3z search_layout_znz.c -lm
Run:   ZNZ=1 ZNZ2=1 XSTAB=1 YOUT=7 KILL1=1 SCORE=p2 SCREEN_REV=1 ONLYC=1 SA=101 SB=101 ./lr3z <seed> <secs> 111 110 111 001 3
       (ONLYC = colour mask scored; SA/SB = det pattern of the D letters, xxx = none). Prints FOUND / NOTFOUND best=..., PARAMS line.
Checkers (python3, sympy; read the last PARAMS line of an output file; run from this folder):
  check_xstab_hyps.py OUT  words per colour, det patterns, stability, kill failures
  check_578e_hyps.py OUT   rank / e2 / trace of F, G, x in Im F^3, Z_c(x,Gy), Z_c(x,G^2y)
  kloop578.py OUT c        colour-c score on the blocks Im F x Im G, Im F x ker G, ker F x Im G, ker F x ker G
  fails578.py OUT c        failing words of colour c up to length 3
Findings: one colour fits all words <= 2 with Z_c(x,Gy), Z_c(x,G^2y) != 0 and x in Im F; at length 3 no fit in > 20 runs,
bests word-exact missing x in Im F (or Z != 0); fits appear if e2(G) = 0 or rank G = 1. With ZNZ2 (forced in 578e by m Z(x,Gy) = n Z(x,G^2y)) even the words over {K0, K1} alone give no fit: bests fail only [K1,K1].

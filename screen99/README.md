# screen99 — bounded witness search for the rank-one screen family

Problem (Lean statement in the unit): letters `(colour in {none,0,1,2}, bit)`; per side a base
matrix `N`, true blank `N + u v^T`, colour-c false `N + a_c b_c^T`, colour-c true adds
`u (v + h_c b_c)^T` (if `p c`) or `(u + h_c a_c) v^T` (else); `det(true c) = 0 <-> s c`.
Left runs the word forwards from `x` (side A), right runs the reversed word from `y` (side B);
score `z_c(w) = L^T W_c R` with `W_c = sum_k P_{c,k} Q_{c,k}^T` (rank <= 2).
Words with <= 1 blank: non-ok for c => `z_c = 0`; ok for c and length <= 3 => `z_c != 0`.

## Usage

    nice -n 10 timeout 600 python3 -I search.py pA sA pB sB MAXL seed seconds [--out FILE] [--range 3] [--hrange 6]
    nice -n 10 timeout 600 python3 -I search.py --check FILE [--maxl K]

* `pA sA pB sB`: 3-letter T/F strings, e.g. `TFF TTF FTF TTT`.
* `MAXL`: rejection checked on all words of length <= MAXL; acceptance on length <= min(3, MAXL).
* Prints `WITNESS` + JSON (N,u,v,a,b,h per side, x, y, P, Q; plain Python lists) after an exact
  integer verification, or `NONE best=<k>` where k is the exactly verified number of violated
  (word,colour) conditions of the best concrete assignment found (W_c = 0 gives the trivial
  bound = number of accepted conditions: 18/90/426 for MAXL 1/2/3).
* `--out FILE` writes the witness (or the best assignment, header `BEST k`) for `--check`.
* `--check FILE` re-verifies exactly (structure, det pattern, every word condition up to
  `maxl` from the file or `--maxl`) and additionally decides the UNBOUNDED rejection condition
  (all word lengths) by an exact 27-dim linear closure (state `L ⊗ (B_{w1}..B_{wn})` per automaton
  state (blank count, bad letter seen)).  Exit 0 iff the bounded check passes.

## Method

Annealing with sequential restarts over integer entries in `[-R,R]` (h in `[-H,H]`); det
pattern is a hard constraint (det of a true letter is affine in h, so h is solved exactly for
`s c = T`).  For fixed A,B,x,y, each `W_c` is found by linear algebra: the annihilator of all
rejected tensors `L(w)⊗R(w)`, intersected with `W r = 0` or `r^T W = 0` for primitive
`r in [-3,3]^3` (rank <= 2), or a generic annihilator element with det 0.  Cost =
accepted rows killed when such W exists, else `nacc + 50*(singular-value closeness terms)`.
Float search; every claimed witness is rebuilt with exact rationals, factored as
`D*W = P Q^T` over the integers, and verified exactly.  Single process, single-threaded BLAS.

Limits: kernel vectors outside `[-3,3]^3` are only found via the generic det-0 test; the
search is heuristic (NONE is not a proof of non-existence).

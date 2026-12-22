# Multi-pin residual cover LP (AG(2,5) 25x30 pattern, rectangle-cover exclusion pieces)

Computes the LP relaxation of: K free closed (maximal all-zero) rectangles, together with fixed closed rectangles, cover every
zero cell; every row and column lies in at least `deg` rectangles; one cell has free multiplicity >= k (`--pin i,j,k --pin-ge`)
and further cells have free multiplicity >= k at the same time (`--extra-pins 'i,j,k;i,j,k'`). Minimises the number of free
rectangles by column generation over all 360,905 closed rectangles (scipy HiGHS). An objective above K rules the pinned case out.

Command (piece with fixed a = rows {0,1,5,6,13,23} and the box of rows {1,4,13,18}, 12 free rectangles):
  python3 -I pin_multi_lp.py --fixed-rows '0,1,5,6,13,23;1,4,13,18' --pin 2,0,4 --pin-ge --extra-pins '12,12,3;20,5,3' --cap 0 --deg 3 --blocks blocks.bin
  -> 'cell 2 0 k 4 obj 12.25326'
Inputs: blocks.bin = the closed-rectangle list of the pattern (pairs of row mask, column mask); numpy + scipy.
Other options: --avoid-ge N (at least N rectangles avoid the pinned cell's row and column), --cross-le N, --deficit-max D
(area deficit budget), --pin-file (one pinned cell per line, a loop). No Lean output: it is a search/relaxation tool.

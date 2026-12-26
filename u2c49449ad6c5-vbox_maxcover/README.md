# vbox_maxcover (AREA54 triple-hit pieces, 2c49449ad6c5)
What it computes: for a pair of closed hits B, C (A = {0,1,5,6,13,23} fixed) on the AG(2,5) 25 x 30 non-incidence table,
D = zero cells not covered by A, B, C. The hypothesis 11|E| <= 3|H| forces 8 closed boxes with >= 2 rows avoiding row 0
to cover >= |D| - floor(3|D|/11) cells of D.
- search_vbox_maxcover.py "B rows" "C rows" [seconds] [seed]: best-response local search for the max 8-box coverage
  (needs blocks.bin = list of all 360,905 closed boxes as (row mask, column mask) uint32 pairs; set its path in the file).
- mkspec_vbox_cover.py B C need out.json: JSON spec for a rectangle-cover CNF encoder (8 closed slots, A/B/C cells skipped,
  no full cover, >= need cells covered, row 0 excluded, lex symmetry breaking) = the exact question.
- mkspec_tail_cover.py B C need out.json [--caps]: the full 11-box tail (3 colour boxes + 8 V) cover with the same bound and caps.
Results (2026-12-26): local search 337-346 vs need 349-351 on all 35 configurations; plain cube-and-conquer on the 8-box
question estimated ~207 h at 10 cores; full tail ~214 h.

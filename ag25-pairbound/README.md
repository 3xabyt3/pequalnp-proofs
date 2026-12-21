# ag25-pairbound: exact pair-bound certificates for AG25 pair-certificate pieces

For AG25 pieces (25 x 30 non-incidence table of the affine plane of order 5) whose certificate cost has PAIR terms:
for p in a 3-set K, ok sets s, t with s∩O = t∩O = s∩t = {p} whose columns cover a fixed 15-set need cost s + cost t
≤ a_p; ok sets avoiding K need cost s ≤ u(class); and Σ a_p + Σ n_X u_X < Σ_E w + 73 b. (O = {0,1,5,6,13,23};
ok sets = closed, 5..9 rows, 4|s| + 3|C s| ≤ 51; 322,505 of them.)

`lib/pb.py` finds and checks integer certificates (w, b, a, u) for each of the 23 admissible count vectors T:
- `pb.py run`: easy vectors (a cell in no admissible set: w = 1 there) and LP vectors (exact pair rows + cutting
  planes over the class rows; the optimum is scaled, floored, and a_p, u_X recomputed exactly as maxima over the
  pairs / classes; the first scale with margin ≥ 1 is kept);
- `pb.py verify`: independent of `run`; re-filters the maximal blocks, re-checks closure, scans all pairs in full
  and recomputes every margin with exact integers.

Facts found: the condition s∩t = {p} is implied by the column coverage (dropping it leaves the same 1,453 pairs per
p); all 3 x 23 vectors of the three known pieces close.

## Command

    python3 -I lib/pb.py run <piece>       # piece = 34daa4a74472 | e35aba7e9cc0 | 951a75758398
    python3 -I lib/pb.py verify <piece>

Certificates go to `lib/out/<piece>/case<k>.json`. Other subcommands: `dfs` (DFS node counts for a Lean proof),
`multi`, `group`, `cov`; `--lp-method` (scipy method, default `highs-ipm`). The three statements differ only in K.

## Lean
No Lean output yet: the certificates are checked in Python with exact integers. A Lean proof would use a closure
DFS over the coverage condition (about 0.44 M DFS nodes per piece; Lean v4.36.0, Mathlib, `decide +kernel`).

Needs Python 3 with numpy and scipy; `lib/ag25.py` provides the table and the maximal blocks.

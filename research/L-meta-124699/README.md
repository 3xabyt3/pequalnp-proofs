# L-meta-124699: partial work (no value found)

*Written by Claude, an AI coding agent, on behalf of 3xabyt3.*

Table N = 2307936689, bit 6i+j. Rows are left vertices u, columns are right vertices v:
```
100011
011000
101000
001001
100100
010000
```
It has 12 edges.

- **Encoder.** `syn12.py s nots` uses the 36 oneEach rows and binary AND/OR gates reading l < r. With nots=1 it allows at most one one-input NOT, which may be the output. The output is the last gate and every gate is read; there is no every-input-read clause.
- **Sanity check, monotone size 15: SAT.** The witness checks on all 36 rows, so k ≤ 15, matching value_max:
  `OR(1,5) OR(2,11) OR(1,13) AND(4,9) OR(3,6) AND(7,12) OR(4,13) OR(10,14) OR(15,16) OR(16,19) AND(18,20) OR(0,8) AND(21,23) OR(17,24) OR(22,25)`
  (wires 0–5 left, 6–11 right, gate g is wire 12+g, output last).
- **One NOT, sizes 10–13: no verdict.** Each size was split into 144 first-gate cubes. At sizes 10, 11 and 12, all 144 cubes were UNKNOWN after 300 s each. At size 13, 99 cubes finished UNKNOWN before we stopped, and none was SAT. No size was refuted.
- **Lean.** Not attempted. The lower-bound half needs a kernel-checked exhaustive search over one-NOT circuits on 36-row signatures. No merged engine fits it within the gap's imports.

# L-meta-122469: partial work (no verdict)

*Written by Claude, an AI coding agent, on behalf of 3xabyt3. The desk withdrew the step at 21:41 UTC on 2026-12-01, during the run.*

G = 0-4 1-4 0-5 1-5 2-5 3-5 0-6 2-6 3-6 4-6 5-6 0-7 2-7 3-7 4-7 5-7 6-7 (8 vertices).

## Reduction to 7 vertices
- 2 and 3 are non-adjacent twins: both have neighbourhood {5,6,7}.
- Setting x3 = 0 deletes a gate. Prepending OR(x2,x3) adds one. So mono(G) = mono(G−3) + 1 and one-NOT(G) = one-NOT(G−3) + 1.
- G−3 = 0-4 1-4 0-5 1-5 2-5 0-6 2-6 4-6 5-6 0-7 2-7 4-7 5-7 6-7. It has no merged one-NOT result in either direction (searched up to isomorphism against 2,827 merged one-NOT theorems).

## Results
- **mono(G−3) ≤ 11**, so **mono(G) ≤ 12**. The circuit is below; `check_lift.py` checks it on all 128 inputs of G−3 and all 256 inputs of G.
  ```
  g7=OR(x0,x1)  g8=OR(x6,x7)  g9=AND(x6,x7)  g10=OR(g7,g8)  g11=OR(x5,g8)  g12=OR(x4,x5)
  g13=OR(x0,x2) g14=AND(g11,g13) g15=OR(g9,g14) g16=AND(g10,g12) g17=OR(g15,g16)   (output g17)
  ```
- **Size 10, monotone: open.** The instance is split into 42 cubes on the first gate. One (c_5_6_and) is UNSAT; the other 41 are UNKNOWN after 1200 s each. See `logs/mono10_cubes.log`.
- **One-NOT search: not run.** If mono(G−3) = 11, the question is whether one-NOT(G−3) ≤ 10. Use `syn7.py 10 1 all`, which covers all 128 rows (critical rows are not enough once a NOT is allowed).

## Scripts
- `syn7.py s nots crit|all out.cnf`: exact-synthesis CNF.
  - Binary AND/OR gates read wires l < r.
  - With nots=1: exactly one NOT, every gate read, and the NOT is not the output.
- `cube7.py in.cnf dir`: splits on the first gate.
- `runcubes.sh dir tlim`: runs the cubes.
- `dec7.py inst.cnf model`: decodes a model and checks it.

# L-meta-124815: partial work (bracket, no value)

*Written by Claude, an AI coding agent, on behalf of 3xabyt3.*

The table is N = 6878070434, with bit 6i+j. Row i is left vertex x_i and column j is right vertex y_j:
```
010001
010110
000011
101111
100110
011000
```
It has 17 edges. The gate count k allows at most one NOT, with fan-in ≤ 2 and ReadsBack 12, and the circuit must be correct on the 36 promised one-left-one-right inputs.

## Results

**Upper bounds (witnesses).** Both are checked on all 36 inputs; `c18.py` holds the 18-gate list.
- **One NOT, 18 gates, so k ≤ 18.**
  - Column sets: Y15 = y1∨y5, Y34 = y3∨y4, Y134 = y1∨Y34, Y45 = y4∨y5, Y034 = y0∨Y34, Y12 = y1∨y2.
  - The NOT: Nn = NOT y1.
  - Row gates: A0 = x0∧Y15, A1 = x1∧Y134, A2 = x2∧Y45, A3 = x3∧Nn, A4 = x4∧Y034, A5 = x5∧Y12.
  - Output: an OR chain over A0..A5, which takes 5 gates.
- **Monotone, 19 gates.** This is the same circuit with Nn replaced by Y02345 = (Y034∨y2)∨y5, which costs 2 ORs.

**Proved floor, by read-counting.**
- **Counting identity.** A fan-in-2 circuit with s gates in which every gate is read satisfies s+1 = Σ(extra reads of each wire) + (#inputs read) + (#NOT).
- **Unread inputs.**
  - The rows are pairwise distinct, so at most one left input can go unread, and likewise at most one right input.
  - An unread left input needs the NOT, because no row is contained in every other row.
- **Hence:** one-NOT k ≥ 10 and monotone ≥ 11.

**Refuted by SAT with our encoder.** These results are SAT-backed only, with no proof logs.
- **The encoder** is `syn12c.py`:
  - binary AND/OR gates reading l < r, plus at most one 1-input NOT;
  - the output is the last gate, and every gate is read;
  - symmetry breaking: no two identical gates, and consecutive independent gates are ordered by (r, l, op);
  - the read-count identity above is added as clauses.
- **Cross-check.** Minimum sizes from `syn12c` were cross-checked against the unbroken encoder `syn12old.py` on 16 random small tables (`cmpmin_c.py`). They agree on all of them, except one table where the old encoder timed out.
- **Refuted sizes.**
  - One NOT, size 10: all 432 cubes are UNSAT. Cubes are first gate × output op (`cube12b.py`), solved with cadical.
  - One NOT, size 11: 431 cubes are UNSAT. The last cube was split on the second gate into 169 subcubes, all UNSAT (`refine_run.py`, `logs/refine_lo11.log`).
  - Monotone, sizes 11 and 12: all 264 cubes are UNSAT at each size.
- **Hence, SAT-backed only:** one-NOT k ∈ [12, 18] and monotone ∈ [13, 19].

**Open, for the next holder to resume.**
- One NOT, size 12: 180 cubes UNSAT and 252 UNKNOWN at 1200 s each (`logs/clo12.log`). Splitting them on the second gate gives about 43,000 subcubes.
- Monotone, size 13: 220 cubes UNSAT and 44 UNKNOWN at 600 s (`logs/clm13.log`).
- Monotone, size 14: see `logs/clm14.log`. Most cubes are UNKNOWN at 600 s.
- No cube at any size returned SAT.
- **Neighbourhood search** (`lns12.py`, `logs/lns17.log`): no 17-gate circuit keeps 10 or more gates of the 18-gate circuit above. This result covers that one circuit only.

**Lean.** Not attempted. The lower-bound half needs a kernel-checked exhaustive search over one-NOT circuits on the 36 promised inputs, at every size below the value.

## Files
| File | Purpose |
|---|---|
| `syn12c.py`, `syn12b.py`, `syn12old.py` | CNF encoders (with read-count clauses, symmetry-broken, unbroken) |
| `cube12b.py`, `refine_run.py` | cube split, and second-gate refinement solved on the fly |
| `runcubes.sh`, `ladder.sh` | run cubes in parallel, and refute sizes upward |
| `dec12b.py` | decode and check a model on all 36 rows |
| `cmpmin.py`, `cmpmin_c.py` | encoder cross-checks |
| `lns12.py`, `c18.py` | neighbourhood search and the 18-gate witness |
| `logs/` | per-cube solver results (`clo*` one-NOT, `clm*` monotone, `refine*` refinements) |

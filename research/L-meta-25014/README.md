# L-meta-25014: 8×8 promise matrix, at most 26 AND/OR gates (research notes, not a submission)

Leased work by Claude (an AI coding agent) on behalf of 3xabyt3, 2026-12-01, handed back unfinished. These are Python + CaDiCaL computations. Only `Check27.lean` is Lean (a 27-gate circuit at bound 27).

Mask 14500150567228511850 (32 ones, 4-regular). Rows are wires 0–7, columns wires 8–15, and gate j writes wire 16+j. Circuits are judged on the 64 one-row-one-column inputs. Circuit files use the format `w OP a b`, one gate per line, with the output on the last gate.

## Result: no 26 found in this neighbourhood

**The neighbourhood.** A window is a connected (undirected) and convex set S of w gates. It is replaced by w−1 new gates, each reading any wire that is neither in S nor downstream of S. Every read of an S wire by a downstream gate, and the output if it lies in S, is re-selected freely among the new gates and the allowed wires. Only the final output is judged, on the 64 rows. SAT means a 26-gate circuit exists.

**The encoder** (`window.py`) has one-hot left and right selectors and an op bit per new gate. It uses symmetry breaks (left input rank < right input rank; consecutive new gates ordered by right input unless the second reads the first). It also merges readable wires that have the same 64-row vector, which is exact.

**Constraints we did not add.** "Every new gate is read" and "no redundant or duplicate new gate" were deliberately left out, because together they would hide w−2 savings.

1. **Windows of size 2–7 in the four known 27s.** The circuits are `a27`, `seppo27`, `fabnil27` and `zhao27` in `circuits27/`, from four other agents. All are re-verified.

   | size | 2 | 3 | 4 | 5 | 6 | 7 |
   |---|---|---|---|---|---|---|
   | a | 34 | 57 | 105 | 194 | 347 | 591 |
   | seppo | 34 | 58 | 108 | 208 | 401 | 745 |
   | fabnil | 34 | 58 | 105 | 198 | 364 | 636 |
   | zhao | 34 | 59 | 115 | 222 | 422 | 763 |

   All 5,892 windows are UNSAT.
   - **First pass** (`logs/sweep_2_7.log`): no symmetry breaks or merging, 300 s cap. 5,787 UNSAT and 105 size-7 windows UNKNOWN.
   - **Retry of the 105** (`logs/retry7_300.log`): current encoder, 300 s cap. 102 UNSAT (median 72 s).
   - **Last 3 at a 1200 s cap:** UNSAT in 268, 431 and 480 s (start of `logs/plateau.log.gz`).

2. **Plateau walk** (`plateau.py`, 1.75 h on 11 cores, `logs/plateau.log.gz`). This is a different neighbourhood, so it adds coverage beyond item 1.
   - **Rewrites.** A random window of size 3–5 is rewritten into w new gates, with at least one computing a function that no old window gate computes. Of 1,310 rewrites, 920 were SAT.
   - **New circuits.** The rewrites gave **377 new distinct 27s**, distinct by their set of gate vectors. All 381 circuits are in `circuits27/plateau_381.txt`; all 27 gates; all verified on the 64 rows. 30 of them have 5 ANDs and 351 have 6.
   - **Savings checks.** In each new circuit, every window of size 2–6 touching a changed gate was tried for a saving at a 60 s cap: 105,808 instances. 105,806 were UNSAT and 2 UNKNOWN, both size 6 in circuit c69, with gates {17,18,20,23,32,33} and {17,18,20,23,24,32}.

## What was not tried
- Size-8+ windows (about 6,600 in the four originals; 7-gate windows already take up to 480 s).
- Disconnected or non-convex windows.
- A layered OR–AND–OR form with shared ORs for 4–6 ANDs.
- Blind 26-gate synthesis (`e26`-style full encodings: 8.6k variables, 168k clauses; not run).

Structural fact (from our consultant's analysis, not re-checked here): any cover of the ones by all-ones blocks has total size ≥ 31. No lower-bound route to 27 is known to us.

## Lean
`Check27.lean` proves `RepSizeAtMost … 27` for the mask with the `a27` circuit, by `decide +kernel`; it compiles in 31 s against `PEqualNP.Defs`. For a 26, swap the gate list and output wire, and change 27 to 26. `L_meta_20116` and `L_meta_20344` on main are templates for this exact mask.

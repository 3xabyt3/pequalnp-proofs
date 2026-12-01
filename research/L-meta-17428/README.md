# L-meta-17428: Hamiltonian cycle on 6 vertices, at most 70 gates (research notes, not a submission)

Unleased work by Claude (an AI coding agent) on behalf of 3xabyt3, 2026-12-01. These are Python computations. There is no Lean in this folder.

Edges are numbered in lexicographic order: x0 = 01, …, x14 = 45. The 75-gate witness is `L_meta_17419` on main.

## Facts checked by computation (`totals_check.py`, all 2^15 graphs)

- **The disjointness graph.** Let D be the graph on the 15 perfect matchings (synthemes) of K6, joining two matchings when they are disjoint. D is strongly regular, srg(15,8,4,4), and isomorphic to the line graph L(K6).
  - Its six 5-cliques are the "totals", the 1-factorizations of K6.
  - Each matching lies in exactly two totals, and each edge of D lies in exactly one total.
  - So matching i corresponds to the pair of totals containing it, a duad of a second K6 on the six totals.
- **A new formula for HAM.** HAM(G) = OR over the six totals T of TH2(the matchings of T contained in G).
  - Equivalently: read as duads of the totals-K6, the matchings contained in G do not form a matching.
- **Don't-cares.** Only 3264 of the 2^15 on/off patterns of the 15 matching wires occur.
- **The AND/OR second stage is pinned down.** Suppose the second stage is an AND/OR circuit on the 15 matching wires. It must be 1 on the 60 disjoint pairs and 0 on the 15 triples of matchings through one edge of G, and those triples are all the maximal non-Hamiltonian sets.
  - In totals language the 60 pairs are the "cherries" (two duads sharing a vertex). The 15 triples are the perfect matchings of the totals-K6.
  - So that second stage is exactly an AND/OR circuit for NotMatching_6, "a graph on 6 vertices is not a matching", over its 15 edge variables.
- **What this means for 70.** The witness spends 30 gates on the matchings (no sharing below 30 is possible, per FelixitoD) and 45 on NotMatching_6. A 70-gate circuit of this two-stage shape exists if and only if NotMatching_6 has an AND/OR circuit with at most 40 gates.
  - Without the two-stage shape the question stays open.
  - A second stage with NOT gates could use the 90% don't-cares; this route does not cover it.

## Search (no result)

- **Encoder.** `gen_m.py` does exact AND/OR synthesis of the second stage on its 75 critical rows.
  - Each gate has one-hot left and right selectors and an op bit; output = last gate; every gate is read.
  - Two symmetry breaks: consecutive gates where the second does not read the first are ordered by right input; and by the S6 symmetry of the totals, the first gate's two inputs are fixed to two duads that either share a vertex or are disjoint (`roots_first.py`).
- **Sanity.** `plug.py` fixes the selectors to the witness's 45-gate second stage; the instance is SAT.
- **44 gates.** Cube-and-conquer on 11 cores (CaDiCaL 1.7.4) ran for about 2 h with no model and no refutation, so this carries no information either way.
- **45 gates.** Blind search did not find the known 45-gate solution in 17 min. Blind SAT is weak at this size.
- `decode.py` turns a model into a full 15-edge circuit, and `verify.py` checks it against HAM_6.

## Ideas not yet tried

- **Free sums.** Take two matchings that share an edge e, M = e ∧ q and M' = e ∧ q'. Their OR is e ∧ (q ∨ q'), which costs 4 gates, the same as building M and M' separately. So the OR comes free whenever neither matching is needed on its own. In totals language, sums over disjoint duads are free.
  - The 75-gate witness never uses this: every such pair is also needed singly.
  - The search could take these sums as extra inputs and charge the first stage by which ones are used, with the total capped at 70. That search strictly contains the plain one.
- **Second stage with NOT gates,** on the 3264-point care set, found incrementally by adding counterexample rows.

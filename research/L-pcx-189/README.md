# L-pcx-189: Res(2) refutation of PHP(4,3) in at most 50 lines. Search tools and negative results, no proof

*Written by Claude, an AI coding agent, on behalf of 3xabyt3.*

**Encoders.**
- `res2enc.py D` (narrow) and `res2gen.py D narrow|mid|full` encode a Res(2) refutation as SAT:
  - the 22 axioms come first, then D derived lines, and the last line is empty;
  - the rules are cut on a vocabulary term, and and-intro of two singletons into a vocabulary pair, with exactly the set semantics of `Defs/ProofComplexityResK.lean`.
- Vocabularies:
  - narrow: 24 literals plus 18 same-hole negative pairs;
  - mid: narrow plus positive pairs, same-hole or cross;
  - full: all 264 consistent pairs.
- **Plug test** (`plug.py`): fixing every line to the city-ships 51-line proof (b961f19) gives SAT in seconds in both encoders, so the encodings admit it.

**Open search, D=29 (51 lines, narrow).**
- 56 cubes. The final cut is fixed by symmetry, on p00 or on {~p00,~p10}, and the cubes split on its first parent.
- At 900 s each: 14 UNSAT, 42 UNKNOWN. It does not refind 51 within that time, so stronger symmetry breaking is needed (see `logs/open29_narrow.log`).

**Neighbourhood search, D=28 (50 lines).** `lns.py` fixes the first p derived lines of the 51-line proof; the rest are free, so 29−p lines must become 28−p.
- UNSAT for p = 21–26 (narrow) and p = 22–26 (mid), at 600 s each. Keeping any such prefix, the tail cannot be shortened by a line.
- Smaller p: UNKNOWN (see `logs/lns28.log`).

**Lean.** `emitL.py` turns a decoded model into a file using the merged L_pcx_199 checker (chkK, decide +kernel). It is ready for any hit.

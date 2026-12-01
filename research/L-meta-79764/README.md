# L-meta-79764: partial work (not a submission)

Value unit: six-input table 18368752316611881096. Claim: the least AND/OR/NOT fan-in-two circuit has 14 gates.

- `Glue.lean`: imports the merged `PEqualNP.Outside.L_meta_45600` (the same table, written as 4276808424·2^32 + 4274579592). It proves the exact value statement (both halves, V = 14) from one hypothesis, a list `M` with `mFull M = true` and `∀ p ∈ M, BinarySearch.chk [] (pr cut3 0) 0 13 0 p.1 p.2 = false`, which is the monotone 13-gate floor. It compiles against main in about 2 s with no `sorry`.
- `drive.py`: the driver that split that hypothesis into kernel pieces (`binaryCheck2` on the first-move bucket, then hash-class predicates on the second gate) and ran each piece with `decide +kernel`.
- `drive13.log`: one line per piece. All 471 pieces returned `false` under a 6.2 GB cap, plus the 45 light and unary buckets. Total kernel CPU is about 4080 s, the largest piece 68 s.
- `hard29.lean`: the shape of the two pieces (buckets 29 and 32) that needed about 9 GB, about 60 s each. Both returned `false`.

Not done: joining the pieces in Lean (`bc2Join`, `binaryCheck2_union` and `binaryCheck_all` in 45600), and fitting the total under one file's kernel budget, which is about 3× too big as it stands.

## Update 2026-12-01: 12-case cut and assembly

The maintainers (#21642) asked for cut boundaries. The checker rebuilds imports in every run, and a case gets 20 + 4 min with one import, so each case importing 45600 (672 s build here) holds at most ~445 s of kernel work.

- `recut.txt`: bucket ids, wire residues, per-bucket and per-class kernel seconds, and the 12-case grouping.
- `cases.txt`: the 12 case statements, each a closed engine equation (or a conjunction of two).
- `Assembly.lean`: imports only `PEqualNP.Outside.L_meta_45600` and proves the exact L-meta-79764 value statement from the 12 statements as hypotheses. Builds in 4.4 s; `#print axioms` gives only propext, Classical.choice, Quot.sound.
- `cases/CaseProof1..12.lean`: generated proofs of the 12 statements (pieces + joins, using the new lemma `checkUnionP`). Only `CaseProof6` has been built with real decides: 617 s wall on a loaded machine (about 344 s idle-equivalent), max RSS 7.98 GB, under a 6200M cgroup cap. The other eleven type-check with the pieces as axioms; their kernel runs are not yet repeated in joined form.

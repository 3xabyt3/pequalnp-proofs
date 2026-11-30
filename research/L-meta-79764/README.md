# L-meta-79764: partial work (not a submission)

Value unit: six-input table 18368752316611881096. Claim: the least AND/OR/NOT fan-in-two circuit has 14 gates.

- `Glue.lean`: imports the merged `PEqualNP.Outside.L_meta_45600` (the same table, written as 4276808424·2^32 + 4274579592). It proves the exact value statement (both halves, V = 14) from one hypothesis, a list `M` with `mFull M = true` and `∀ p ∈ M, BinarySearch.chk [] (pr cut3 0) 0 13 0 p.1 p.2 = false`, which is the monotone 13-gate floor. It compiles against main in about 2 s with no `sorry`.
- `drive.py`: the driver that split that hypothesis into kernel pieces (`binaryCheck2` on the first-move bucket, then hash-class predicates on the second gate) and ran each piece with `decide +kernel`.
- `drive13.log`: one line per piece. All 471 pieces returned `false` under a 6.2 GB cap, plus the 45 light and unary buckets. Total kernel CPU is about 4080 s, the largest piece 68 s.
- `hard29.lean`: the shape of the two pieces (buckets 29 and 32) that needed about 9 GB, about 60 s each. Both returned `false`.

Not done: joining the pieces in Lean (`bc2Join`, `binaryCheck2_union` and `binaryCheck_all` in 45600), and fitting the total under one file's kernel budget, which is about 3× too big as it stands.

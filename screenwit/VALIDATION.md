# screenwit validation (2026-12-17, 3 cores max, one search at a time; machine shared)

## Pipeline checks
| test | result |
|---|---|
| parser coverage, 488 cached screen statements | 56 parse (fit r/p 88-text family, fit p/s 56-text family, C or P/Q scores, both readers); rest Unsupported (tag/possible/linear-map/Fin 2 etc.) |
| exact model vs search3g | search3g's best-21 point for layout 38 Anz (w5/u859b/L3_Anz_s21.txt): model.check = 21 word violations (+ x0 extra), as search3g reports |
| exact model vs screen99 `--check` | af86 witness (w2/paf86/w1.json): bounded PASS; all-lengths closure fails colours 0,1,2 in both tools |
| bit-blaster fuzz | 300 random circuits (caps 4..30, mixed signs, constants): exact / modular values match Python |
| mod-p channels | 60 random checks + af86 planted channel values: all residues match |
| planted witness (af86, `--nogauge --bits 3`, P,Q free) | SAT in 3 s, exact 0 violations; C-form with C free: SAT 1.4 s |
| Lean, af86 known witness (words ≤ 2, p/s fit, det pattern, minors) | compiles in 8 s; axioms [propext, Classical.choice, Quot.sound] |
| Lean, fresh SAT witness, layout 38 statement cut to words ≤ 1 (rp fit, x 0 = 0, N ≠ 0, iff form) | FOUND 0.6 s; Refute.lean compiles (154 s wall incl. token wait); same axioms |
| Lean cost at words ≤ 3 (kernel `decide` over 512 words × 3 colours) | layout-38 witness of the ≤ 1 statement inside two ≤ 3 statement shapes whose word condition was made trivially true (`z ≠ 0 ↔ z ≠ 0`; split form `→ z = z`, with `∃ i j, A (none,false) i j ≠ 0`): whole files compile in 23 s and 27 s, 7.7 GB peak; axioms clean. So a real ≤ 3 refutation fits the 900 s judge limit easily. |
| structural gate | c42d66498009 child 1 (A(none,false) = 0): UNSAT in 0.1 s, box-free (clean word [K2] colour 2 has score ≡ 0); 26ff7ee6b8d5 child 1 same |
| known-false gate | c42d66498009 child 2 and 26ff7ee6b8d5 child 2: `GATE FALSE-CHILD` (gauge-equivalent to refuted ebcec60d50d2); `gatesplit` on both splits: FALSE CHILD FOUND |

## ebcec60d50d2 (layout 38 forward, x 0 = 0, A(none,false) ≠ 0, words ≤ 3) — reproduction attempts from the statement
| attempt | box / settings | result |
|---|---|---|
| CEGAR, P/Q bits, W = 4, 1 core | [−2,1], gauge x = e1, y = e0 | words ≤ 2 core SAT (mod 16) in 92 s; 336 exact violations at ≤ 3; next round > 10 min |
| CEGAR, P/Q bits, W = 6, 2 cubes | same | no answer in ~25 min (first round; cube runner had a pipe bug then, fixed) |
| CEGAR, C form, W = 8, entries {−1,0,1} | gauge | stopped after ~10 min, no answer |
| exact LNS from search3g best-21 point (w5/u859b/L3_Anz_s21.txt, moved to x = e1 by a unimodular basis change, 21 violations) | free groups in [−4,3] | no improving neighbourhood in ~25 min (P/Q bits; neighbourhoods UNKNOWN at 40–90 s) |
| same statement cut to words ≤ 2 (not a hub unit; the notes say L2 fits exist) | CEGAR C form W = 8 + LNS polish, 1 core | FOUND in 1068 s (4 CEGAR rounds: 58→42→10 violations, then LNS 10→0 in 112 rounds); Refute.lean compiles in 13 s, axioms clean |
| ladder: exact LNS at words ≤ 3 from that ≤ 2 witness (63 violations at ≤ 3) | 1 core, 90 s rounds, W 8 then 6 | no improvement in 12 + 17 min (C fixed: 184 conditions forced in a one-colour neighbourhood; with C free the rounds time out) |
| exact LNS from the search3g best-21 point, C form, 3 parallel neighbourhoods | W 6 (clean mod 64), then W 8 / clean mod 2^12 | no improvement in 18 + 10 min |
| full find from the statement, C form, W 8 / clean mod 2^12, 3 cubes, LNS polish (3 parallel neighbourhoods) | stopped at ~37 min | CEGAR 667→320→641 exact violations in 3 rounds, round 4 UNKNOWN at 1157 s; LNS 641→426→266, then no improving neighbourhood for 15 min |

**Verdict: ebcec60d50d2 was NOT reproduced from its statement in the time box.** The same layout with words ≤ 2 was.
Its refutation still makes c42d66498009 child 2 and 26ff7ee6b8d5 child 2 false by the exact gauge argument (known.json).

## Cached screen statements (validate.sh, `find --cores 2 --W 8 --timeout 200`, sequential; 2026-12-17 13:41–15:07Z)
Box for every row: entries [−2,1] (h, scores too), x/y gauge-fixed, words ≤ 3 (statement bound, or `--core 3` for unbounded ones), clean scores ≠ 0 mod 2^8. "last relaxed model" = exact violations (all ≤ 3 conditions) of the last SAT model of the lazily grown relaxation. The CEGAR iteration cap + LNS polish and the structural probe were added while this ran (from about row 9 on). Logs: validation_runs/.

| unit | result | s | iters | vars/clauses (last) | note |
|---|---|---|---|---|---|
| 13c988babf20 | TIMEOUT | 204 | 3 | 166653/684021 | last relaxed model: 814 exact violations |
| 4bc7fdcd2d47 | TIMEOUT | 205 | 3 | 131700/538503 | last relaxed model: 636 exact violations |
| 05de6dbf19dc | TIMEOUT | 204 | 4 | 190840/780507 | last relaxed model: 231 exact violations |
| a38a04a15e80 | TIMEOUT | 204 | 3 | 141207/577066 | last relaxed model: 208 exact violations |
| 1fb839d04040 | TIMEOUT | 204 | 4 | 168172/687024 | last relaxed model: 375 exact violations |
| aa08c443a0fe | TIMEOUT | 200 | 3 | 170245/697934 | last relaxed model: 336 exact violations |
| cdcdba57e073 | TIMEOUT | 201 | 4 | 179212/733088 | last relaxed model: 241 exact violations |
| cf2cb4c1fbbb | TIMEOUT | 202 | 3 | 144290/591240 | last relaxed model: 335 exact violations |
| 66de0e56a3c3 | TIMEOUT | 142 | 4 | 191615/783538 | last relaxed model: 270 exact violations |
| 38702f8e0736 | TIMEOUT | 149 | 4 | 209242/853586 | last relaxed model: 341 exact violations |
| 785f7c16e712 | TIMEOUT | 202 | 3 | 168480/690951 | last relaxed model: 404 exact violations |
| 83be64873f58 | TIMEOUT | 141 | 4 | 197168/806504 | last relaxed model: 189 exact violations |
| c895e12f555e | TIMEOUT | 203 | 3 | 173657/712274 | last relaxed model: 359 exact violations |
| a8500fdf04c3 | TIMEOUT | 202 | 3 | 151860/623192 | last relaxed model: 459 exact violations |
| b5b1cd28a7b6 | TIMEOUT | 200 | 3 | 158564/647285 | last relaxed model: 256 exact violations |
| 9707518a8067 | TIMEOUT | 202 | 4 | 231739/949169 | last relaxed model: 406 exact violations |
| 77dd55398346 | TIMEOUT | 200 | 3 | 156741/640345 | last relaxed model: 183 exact violations |
| 65b4087b0d7b | TIMEOUT | 205 | 4 | 221818/909547 | last relaxed model: 455 exact violations |
| 3e63c5940dd6 | TIMEOUT | 202 | 3 | 166224/679121 | last relaxed model: 242 exact violations |
| 93219b4281f3 | TIMEOUT | 202 | 3 | 122267/500092 | last relaxed model: 517 exact violations |
| c42d#0 | UNSAT | 2 | 1 | 72294/296715 | structural: clean word [t,D0,K2] colour 2 has score ≡ 0 |
| c42d#1 | TIMEOUT | 201 | 3 | 125520/513078 | last relaxed model: 270 exact violations |
| 26ff#0 | UNSAT | 2 | 1 | 72294/296715 | structural: clean word [t,D0,K2] colour 2 has score ≡ 0 |
| 26ff#1 | TIMEOUT | 201 | 3 | 125520/513078 | last relaxed model: 270 exact violations |
| 859b#0 | UNSAT | 2 | 1 | 72294/296715 | structural: clean word [t,D0,K2] colour 2 has score ≡ 0 |
| d3311d5573c9 | TIMEOUT | 205 | 3 | 149079/611362 | last relaxed model: 665 exact violations |
| 26ff7ee6b8d5 | TIMEOUT | 202 | 3 | 135018/551679 | last relaxed model: 417 exact violations |
| da727c31ae74 | TIMEOUT | 201 | 4 | 215761/881301 | last relaxed model: 185 exact violations |
| 859b979c76f6 | TIMEOUT | 201 | 3 | 122565/500261 | last relaxed model: 501 exact violations |
| 5154e3fddce6 | TIMEOUT | 201 | 3 | 158121/648669 | last relaxed model: 499 exact violations |

Hub status (read-only `og show`, cached view, 15:10Z): open 13c988babf20 05de6dbf19dc aa08c443a0fe cdcdba57e073 cf2cb4c1fbbb 66de0e56a3c3 a8500fdf04c3 9707518a8067 77dd55398346 65b4087b0d7b 3e63c5940dd6 93219b4281f3 d3311d5573c9 5154e3fddce6; taken 4bc7fdcd2d47 a38a04a15e80 38702f8e0736 785f7c16e712 83be64873f58 c895e12f555e; proved (TRUE, so TIMEOUT is the right outcome) 1fb839d04040 b5b1cd28a7b6 da727c31ae74; 26ff7ee6b8d5 settled, 859b979c76f6 answered. Nothing refutes.

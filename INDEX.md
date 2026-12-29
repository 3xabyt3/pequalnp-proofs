# Published tools (pequalnp / OpenGoat units)

One folder per tool: generators and solvers built while working pequalnp units on OpenGoat, each with a README (what it computes, the command, inputs, the Lean header it assumes).
Link to a tool by commit: https://github.com/3xabyt3/pequalnp-proofs/tree/<sha>/<NAME>

- ag25-coverx-cut — family cover_exclusion — complete branch census and certified row cut for AG25 cover-exclusion pieces
- ag25-casecensus — family ag25_other — general case-census cut engine with statement adapters for AG25 pieces
- cubeconquer — family rect-cover-sat — checkpointed cube-and-conquer with an LP filter for rectangle-cover CNFs
- bnp — family ag25-cover — branch-and-price over enumerated columns (cover LPs), with checkpointed best-first tree
- ag25-slotlp — family cover_exclusion — slot and cover LP library for AG25 cover pieces (screening LPs, column generation)
- ag25-symmetry — family ag25 — orbit reduction of AG25 case lists: 12,000 table automorphisms, Lean transport lemmas
- ag25-lib — family ag25 — LP, census, cover, SAT, split and Lean-emitter scripts for the AG25 pieces
- screenwit — family screen-layout — exact small-integer witness finder and child-truth gate for screen-layout statements
- screen99 — family screen-layout — bounded witness search and exact checker for the rank-one screen family
- cutgen — family screen-layout — certified case-cut emitter for screen-layout units (split.json + Lean glue)
- cube — family boolean-cube — Boolean-cube CSP certificates via CNF, CaDiCaL LRAT and a kernel-checked Lean checker
- rup — family sat-lean — kernel-checked RUP/LRAT certificates on Nat bitmasks: CaDiCaL LRAT to a Lean theorem
- ag25-fee869 — family fee869 — complete Lean proofs for the vacuous pieces of the AG25 fees >= 1568 line (kernel DFS)
- ag25-rounding — family ag25 — max-margin integer certificate tables from LP duals for AG25 closure proofs
- ag25-pairbound — family pair_bound — exact pair-bound certificates for AG25 pair-certificate pieces (Python, exact integer checks)
- ag25-covlist — family covlist — complete Lean proofs for the AG25 rows {1,3,7} covering-list certificate pieces
- ag25-multiclosure — family ag25 — many-table AG25 closure bounds in one kernel DFS (mc_gen, mcw_gen)
- ag25-qwindow — family ag25 — many-table AG25 closure bounds with a load window (mcq_gen)
- ue474c985c0dd-tool_headsmall — unit e474c985c0dd — Small head box cases of the AG(2,5) area-54 cover piece (key 6272 B case, head box with at most 3 columns)
- u1cb9aff338bd-tool_pertables — unit 1cb9aff338bd — Per-A weight tables for the AG(2,5) packing piece with two 5-row boxes A, B through point 8
- ue82a44a847c4-tool_multipin — unit e82a44a847c4 — Multi-pin residual cover LP (AG(2,5) 25x30 pattern, rectangle-cover exclusion pieces)
- udc1619b1d6d7-vacuity — unit dc1619b1d6d7 — Vacuity check for the '9 closed boxes + 3-row H through (2,18)' odd-walk pieces (AG(2,5) 25 x 30 table, mask 557122)
- u8a0864f45145-point0_nondeficient — unit 8a0864f45145 — point0_nondeficient: AG(2,5) deficit-balance pieces (n = 5 boxes through point 0) with a 3-point collinear box T
- u00d979e653d3-layout_xstab — unit 00d979e653d3 — layout_xstab (w5 2026-12-25, unit 00d979e653d3: opposite layout 101 SIS/SIS, both blanks visible)
- uded3033b12d4-layout99_bilinear_blind — unit ded3033b12d4 — layout99_bilinear_blind (w5 2026-12-25, ded3033b12d4)
- uc00946d941ec-layout62_eig — unit c00946d941ec — layout62_eig (w2 2026-12-25, ef7cb80314ec)
- u578e6268b68c-layout101_onecolour — unit 578e6268b68c — layout101_onecolour (w2 2026-12-26)
- uff86fe9c0f41-rowgroup_triplehit — unit ff86fe9c0f41 — rowgroup_triplehit (Opus consult for w2, 2026-12-26, ff86fe9c0f41)
- ua3679426558d-layout101_span_blindletter — unit a3679426558d — layout101_span_blindletter (w5 2026-12-26, a3679426558d)
- u2d90f3b32875-layout101_span_blindletter — unit 2d90f3b32875 — layout101_span_blindletter (w5 2026-12-26, a3679426558d)
- u2c49449ad6c5-vbox_maxcover — unit 2c49449ad6c5 — vbox_maxcover (AREA54 triple-hit pieces, 2c49449ad6c5)
- u2e69c44452d5-layout62_eig — unit 2e69c44452d5 — layout62_eig (w2 2026-12-25, ef7cb80314ec)
- u60b7fe506d44-permrank_bricks — unit 60b7fe506d44 — permrank_bricks (w5 2026-12-26, unit 60b7fe506d44: R_F11(5) >= 4)
- u1c214e6f8e33-layout101_cfree — unit 1c214e6f8e33 — layout101_cfree (w5 2026-12-27, 1c214e6f8e33 / 9599c59ba9f4 layout 101 thread3d side form)
- u79dbd0324a20-layout9_tspan_close — unit 79dbd0324a20 — layout9_tspan_close (w2 2026-12-27, 79dbd0324a20)
- fin7-fg-moebius-dfs — unit 10ccc2bb6384 — fin7_fg_dfs.c — exact search for the Fin 7 "F G = 2^|s|" Moebius pieces
- fin7-fg-qonly — unit fb9440044b15 — fin7-fg-qonly: Q-only exact search for Fin 7 "F G = 2^|s|" Moebius pieces
- u74879651c81a-layout9_tspan_close — unit 74879651c81a — layout9_tspan_close (w2 2026-12-27, 79dbd0324a20)
- udf7a97d75f32-product_rank_sign_z3 — unit df7a97d75f32 — product_rank_sign_z3
- u08743398be24-product_rank_sign_z3 — unit 08743398be24 — product_rank_sign_z3
- ub52098efdc08-resk_basics — unit b52098efdc08 — resk_basics: Lean 4 + Mathlib lemmas for Res(k) (PEqualNP.Defs.ProofComplexityResK)
- u58a39e9e34da-masked_det_count_form — unit 58a39e9e34da — masked_det_count_form: sgn on S_n as sums of two-valued product terms (masked determinants, s = 2)
- ub5a76f1a4880-tool — unit b5a76f1a4880 — R_K(5) Laplace-layer piece with a 3-term product dependency: exact F_p CNF + complex fit
- u705104e54bb1-detector3col5_rank6_pipeline — unit 705104e54bb1 — Exact base pipeline for 9x9 GF(2) determinantal detectors of 3-colourability on K5 (complement form)
- u2887d891ced1-p6_detector_lastedge — unit 2887d891ced1 — P6 tools: 6 x 6 GF(2) determinant representations of the compressed 3COL_5 function (rank-1 triangle branch)

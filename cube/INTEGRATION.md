# cube integration (proposed lines; shared files were NOT edited — owners apply them)

Tool: `tools/cube/` (idea #5 phase 1, 2026-12-17). Boolean-cube CSP → CNF → CaDiCaL `--lrat` → `tools/rup/emit.py`
+ `CubeLib.lean` (CSP certificate: every CNF clause is checked by the kernel against the constraint it encodes)
+ `FQGlue.lean` (statement glue for the eight-coordinate `Q := F s + F sᶜ` pieces, family 76397e124c34).
Kernel only (`decide +kernel`); axioms propext / Classical.choice / Quot.sound.

Files: `csp2.py` (CSP over linear forms, CNF, pcodes = CubeLib.evalP), `fq2.py` (FQ model; fact-index layout =
`FQGlue.fqFact`), `pipeline.py` (CNF → LRAT → reduced CNF → emit → trees VT/GT/CT/AT + range checks), `gen.py`
(router entry), `run_family.py` (no-compile sweep). `csp.py`, `fq.py`, `fit.py` = first SAT probes (old encoding).

## 1. routes.json row (router build agent applies it)
```
"cube_fq": {
  "match": "statement contains 'let Q := fun s : V => F s + F sᶜ' and the FQ core (F ∅ = 1, F univ = -1, F s ∣ 2^|s|, pair table, Q quadratic, Q {0,1} = -18)",
  "tools": [{"name": "cube:fq", "kind": "kbfile",
             "cmd": "python3 -I {T}/cube/gen.py {MAIN} {OUT} --work {W}/cube --timeout 600",
             "budget": 1500,
             "on_exit": {"2": "next", "3": "refute", "4": "split", "5": "next"}}],
  // exit 4 on bfe91ca205fd / f0a0cc0604c2 = S6 split ready in OUT.split/ (split_glue.lean + split.json, 3 children;
  // OG.Split.S_PLACEHOLDER_<id> and the header to be replaced from the task's split.json); exit 0 on their children
  "hints": {"split": "exit 4 = UNSAT but > 7.5 M hint literals: the per-case proofs are ~16 M (a = 1) / ~48 M (4a75); the nd-graph on {2..7} pinned (hexagon / two triangles) gives 1.2 M. S6 relabelling lemma DONE (S6Lib.lean): bfe9 / f0a0 get a ready split in OUT.split/",
            "next": "exit 5 = recognised but a hypothesis shape has no glue (mod-9 D / dsum9 variants, a ∉ {0,1}, J-sums)"}
}
```
Compile of exit 0 files: `lean_compile.sh OUT` (files are 4-5 MB).

## 2. tools/TOOLS.md (append one line)
```
- tools/cube/ — Boolean-cube CSP certificates (subagent 2026-12-17; INTEGRATION.md there): `python3 -I tools/cube/gen.py MAIN OUT` for the eight-coordinate `Q := F s + F sᶜ` pieces (76397e124c34); exit 0 proof / 2 not template / 3 SAT on exact model / 4 too big (split) / 5 recognised, glue missing. CubeLib.lean (generic: groups = linear forms of x, constraints definitional or fact-backed, clause validity by region enumeration) is reusable for any finite family: write a fq2-style model + a glue file proving the facts.
```

## 3. judgefit (model.json row `cube_rup`, added by this agent; backup model.json.bak-2026-12-17-cube)
`python3 -I tools/judgefit/judgefit.py plan cube_rup nodes=<hint literals> K=<file MB>`:
time = c0 + c1 · (hint literals / 1000) + c2 · MB (see model.json for the fitted numbers and their basis),
GB = const p90. `plan auto` does not detect cube files (judgefit.py not edited).

## 4. Measurements (2026-12-17)
- End to end (kernel only, `#print axioms` = propext / Classical.choice / Quot.sound): `out/demo_hex.lean` =
  bfe91ca205fd's hypotheses (FQ core + H12 mod 3 + H13) with the A-structure replaced by an explicit nd-pattern
  (a = 1, hexagon on {2..7}): 1.20 M hint literals, 17.7 k CNF clauses, 4.2 MB, compile 623 s / 8.0 GB (one core,
  `Elab.async false`). Cost split (profiled): RUP ≈ 100 s, base ≈ 60 s, clause checks the rest.
- Generic unit path (gen.py MAIN OUT, hypotheses found by `assumption`, fq_h14 A-structure glue incl. counts):
  `out/test_bfe9_hexpins.lean` = bfe91ca205fd's exact statement plus 27 extra nd-pin hypotheses: 1.38 M hint
  literals, compile 551 s / 8.1 GB, axioms clean.
- Real units (gen.py, no compile; results in the subagent report): the solved FQ units are UNSAT
  but far too big in one file (4a75 128 M, 8aed 140 M, 151919 / ab07 204 M hint literals on the relaxed
  mod-3 encoding; bfe9 / f0a0 > 600 s CaDiCaL). The old `fq.py` encoding gave 16 M per case (a = 1).
- S6 canonical route (step 2, 2026-12-17; README.md "Canonical S6 route", `S6Lib.lean`, `s6.py`): DONE for
  bfe91ca205fd / f0a0cc0604c2. Hint literals per case (A = 0 HEX / 0 TRI / 1 HEX / 1 TRI): 1.09 / 0.92 / 1.20 /
  0.90 M (eq and ne equal ±3), CaDiCaL ~12 s each; whole unit 4.12 M ⇒ judgefit SPLIT (≈ 2150 s), each case TIGHT.
  `out/s6/glue_eq.lean` (unit from the 4 case statements) 65 s; `out/s6/case_eq_1_HEX.lean` 615 s / 8.5 GB;
  `out/s6/split_eq/split_glue.lean` (unit from 3 children, case 1 TRI in-file) 596 s / 8.5 GB, axioms clean;
  `out/s6/child_eq_1_HEX/Proof.lean` (largest child, via gen.py exit 0) 491 s / 8.5 GB, axioms clean.
  f0a0: `out/s6/split_ne/` generated (same shape), not compiled.
  gen.py on the unit → exit 4 + OUT.split/ (certified split, 3 children); on a child → exit 0.
- Still open: (2) glue for the mod-9 D / dsum9
  variants and the J-sum / `a ∉ {0,1}` pieces; (3) faster clause checks (packed atoms instead of List Int).

## 5. work/notes/families.md (proposed line under "Eight-coordinate cubic-support pieces")
```
- (2026-12-17, tools/cube) FQ pieces ('Q := F s + F sᶜ'): tools/cube/gen.py MAIN OUT (exit 0/2/3/4/5, INTEGRATION.md). Pipeline proved end to end on bfe9's hypotheses + explicit nd-graph (out/demo_hex.lean, 623 s). Whole units UNSAT but 128-204 M hint literals. S6 route (S6Lib.lean, s6.py) DONE for bfe9 / f0a0: unit = 4 canonical cases (a ∈ {0,1} × hexagon / two triangles), 0.9-1.2 M each, ~615 s per case file; whole unit SPLIT -> gen.py writes the lesson-15 split (case a=1 TRI in the glue, 3 children); children prove in one file (gen.py exit 0).
```

# rup integration (proposed lines; shared files were NOT edited — owners apply them)

Verdict: GO for idea #5 (Boolean-cube families), conditional GO for small residual AG25 covers (README).
There is no automatic family route yet: every use needs a family-specific CNF generator + statement glue,
so the router gets a hint, not a tool entry.

## 1. tools/TOOLS.md (append one line)
```
- tools/rup/ — kernel-checked SAT certificates (subagent spike 2026-12-17; README there): `cadical -q --lrat=true --no-binary X.cnf X.lrat` (exit 20) → `python3 -I tools/rup/emit.py X.cnf X.lrat OUT.lean --trim-cnf --renumber [--glue-def G.lean --glue-term "gen …"]` → compile.RupLib.lean = Nat-bitmask RUP checker + soundness proof (decide +kernel only; axioms propext/choice/Quot.sound). Cost ≈ 7 s + 1.5 s/MB + 80 µs per hint literal, ~7 GB + 0.2 GB/MB: fits ≤ ~7.5 M hint literals (≈ 2.5 M hints, CaDiCaL --lrat runs up to ~6 s); 4c51 case (4,7)#20: 1.1 M hint lits, 85 s; #1: 5.6 M, 521 s (TIGHT). RUP only (no RAT). The statement glue (unit hypotheses ⇒ CNF satisfiable, or `agree` with a Lean clause generator as in glue/php.lean) is per family.
```

## 2. Router (tools/ag25/pipeline/routes.json, owned by the router build agent)
Hint only, in the `ag25_other` row (and `_default` if it has hints):
```
"sat": "finite case split with a fixed CNF per case: if CaDiCaL --lrat proves each case UNSAT in <= ~5 s (<= ~2.5 M hints / 7.5 M hint literals, check with tools/rup/emit.py --stats-only), tools/rup gives kernel-checked UNSAT theorems (README); needs a Lean CNF generator + glue lemma for the family first"
```
No `tools` entry until a family has a generator (then: `{"name": "rup:<family>", "kind": "kbfile", "cmd": "<family generator> && python3 -I {T}/rup/emit.py … --glue-def … --glue-term …", "budget": 900, "on_exit": {"2": "next"}}`).

## 3. judgefit (tools/judgefit, owned by its build agent)
Model row for `rup` files: compile wall ≈ 7 s + 1.5 s per MB of file + 80 µs × hint literals (the stats line of
`emit.py --stats-only`, column 7), maxrss ≈ 7 GB + 0.2 GB per MB of file. Measurements: out/measurements.tsv.

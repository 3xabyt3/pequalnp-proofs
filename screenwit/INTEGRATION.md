# screenwit — integration lines (NOT applied; the owners of these shared files apply them)

## tools/TOOLS.md (one line, after the screen99 line)
- tools/screenwit/screenwit.py — exact small-integer SAT witness finder for screen-layout statements (fit r/p or p/s, P/Q or C scores, forward/reversed reader, ≤1 blank, words ≤ L): `find SRC --cores 3 --timeout 600 --out DIR --compile` (FOUND = exactly checked witness + kernel-only Lean refutation for length-bounded statements), `lns SRC START` (exact LNS from a search3g PARAMS file), `gate`/`gatesplit` child-truth gate for "words ≤ L" cuts (UNSAT in a box is NOT a proof), `check SRC W.json` (exact + all-lengths closure). README inside.

## work/notes/families.md — "Screen layouts / paired-scan …" section, replace the "Cut:" sentence's last clause and add one line
Cut: … Before ANY such cut run `python3 -I tools/screenwit/screenwit.py gatesplit split_<id> --cores 3 --timeout 600` (after `cutgen emit … --check`): exit 1 = a child has a witness (do NOT hand in; the child is false), exit 0 = no witness in the box (weak evidence only), exit 2 = undecided.
When the hub refutes a screen statement, add its row to tools/screenwit/known.json (key = `python3 -I -c "import sys; sys.path.insert(0,'tools/screenwit'); import screenwit,parse; print(screenwit.canon_key(parse.parse_text(open('<Main.lean>').read())))"`); the gate then flags every gauge-equivalent child at once.
Refute: a length-bounded screen statement (≤ 3) with a witness → `screenwit.py find SRC --out DIR --compile` (or `lns SRC <search3g output>`), Refute.lean is `theorem <same name> : ¬ (statement)`; hand in as a refutation after a compile PASS.
Gauge fact (exact, for cut planning): conditions `x i = 0` / `x i ≠ 0` (and on y) do not change truth of a screen statement whose other conditions are coordinate-free (GL(3,ℤ) conjugation moves any primitive x to any e_j). So c42d66498009 child 2 (Anz, ≤ 3) and 26ff7ee6b8d5 child 2 (x0 ≠ 0, Anz, ≤ 3) are FALSE because ebcec60d50d2 (x0 = 0, Anz, ≤ 3, same layout 38 forward) is refuted. Never cut by an x/y coordinate case. Likewise the parents 26ff7ee6b8d5 (x 0 ≠ 0, all lengths) and 859b979c76f6 (x 0 = 0, all lengths) are the same statement up to this gauge (screenwit canon_key), so a proof or refutation of one transfers to the other.

## WORKER_BRIEF.md — the "Short-word cuts" bullet, append
… Exact gate: `python3 -I screenwit.py gatesplit <split dir> --cores 3 --timeout 600`; exit 1 ⇒ never hand in.

## cutgen hook (tools/cutgen/cutgen.py is not edited)
In `emit … --check`, after the PASS/FAIL table, when `--maxlen` was given, run
`python3 -I screenwit.py gatesplit <outdir> --cores 3 --timeout 600`
and print its last line (`GATESPLIT PASS|FALSE CHILD FOUND|UNDECIDED`) as an extra table row; OVERALL becomes FAIL on exit 1.
Exact code (cutgen.py, in `check_dir`, just before `return rows`; rows are (name, ok: bool, info)):
```python
    if any('w.length ≤' in c for c in kids):          # a "words ≤ L" cut
        g = subprocess.run(['python3', '-I', 'screenwit.py', 'gatesplit',
                            os.path.abspath(d), '--cores', '3', '--timeout', '600'], capture_output=True, text=True)
        last = (g.stdout.strip().splitlines() or ['no output'])[-1]
        rows.append(('screenwit gate', g.returncode != 1, last[:200]))   # exit 1 = a child has a witness/known false
```
(`table()` then prints OVERALL FAIL on a false child; exit 2 = undecided is shown but does not fail the cut.)

## Router (tools/ag25/pipeline; owned by the router build agent)
classify.py returns `non_ag25` before the rules run, so screen statements need a pre-check there:
`screen_layout` if the collapsed statement matches all of `fit\s+A\s+!\[`, `\(none,\s*true\)`, `\.isNone\)\.length\s*≤\s*1`.
routes.json entry:
```json
"screen_layout": {
  "tools": [
    {"name": "screenwit", "kind": "file",
     "cmd": "python3 -I {T}/screenwit/screenwit.py find {main} --cores 3 --timeout 900 --out @OUT@.d --compile && cp @OUT@.d/Refute.lean @OUT@",
     "budget": 1100, "on_exit": {"0": "refute", "2": "next", "3": "next"}}
  ],
  "hints": {"refute": "screenwit found an exact witness: Refute.lean is the refutation (¬ statement)"},
  "portfolio": true
}
```
(exit codes of `find`: 0 FOUND, 3 UNSAT in box, 2 timeout/give-up/unsupported.)

# INTEGRATION: calling round.py from the pipelines' integer-table stage (proposed, NOT applied)

The rounding tool does not edit shared files. These are the proposed edits; each keeps the old path behind a flag.
Entry point for both: `round.round_table(B, objs, rhs, cap, y, ub=None, lb=None, time_limit=60, radius=2)`
→ `(w int64, min margin obj·w − rhs, max block load, info)`. It returns the best of (a) the old floor + greedy
+1 repair, (b) floor + greedy max-slack raise, (c) the max-margin MILP in the box [floor(y)−2, ceil(y)+2], so it is
never worse than the old path, and it re-checks the result on every block (assert). Cost: the MILP time limit
(30–60 s per table; stops earlier when optimal).

## 1. tools/ag25/reserve/reserve_gen.py

Flag (next to `--keep`, line ~53):

    ap.add_argument('--rounding', default='milp', choices=['milp', 'floor'],
                    help='integer tables: max-margin MILP (tools/ag25/rounding) or the old floor + greedy repair')
    ap.add_argument('--milp-time', type=float, default=45)

Top of `round_table(w, objs, target)` (line ~556), before the old body:

    if ARGS.rounding == 'milp':
        sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'rounding'))
        import round as RD
        wi, mn, mx, _ = RD.round_table(INCm(), np.array(objs), target, CAP, w, ub=WMAX,
                                       time_limit=ARGS.milp_time)
        return wi, mn + target, mx          # callers expect min(obj·w), not the margin

(`INCm()` is over CELLS = the ok cells in i*30+j order, which is what `RD.Problem.from_arrays` expects.)
Effect: the common / merge / per-case tables keep the LP margin up to a few units, so merges that the old path
rejected at "LP 30093, integer 30004" pass, and fewer tables remain (K).

Recommended second change (method, same file): after the common LP fails and before the per-case LPs, try ONE
common table per (p, l) block (loop over `blocks`, `lp([objs[k] for k in unordered if k[0] == bi])`,
`round_table(...)`). On 4af69d97a68b that is the whole job for l = 19 and l = 24 (see README results).
`--maxk + --maxmerge` early exit (75 cases) then has to move after this step.

## 2. tools/ag25/pipeline/fam_residual478.py, `tables_stage` (lines 269–321)

Switch: `run(..., rounding='milp')`, CLI `--rounding floor` keeps the old path. Replace the `else:` branch body
(from `y = np.array(r['w'])` to the `W = {...}` line) by:

    y = np.array(r['w'])
    o = _objrow(A, var).astype(np.int64)
    if rounding == 'milp' and spec['cellmode'] != 'nonzero':
        sys.path.insert(0, C.TOOLS + '/ag25/rounding')
        import round as RD
        w, _, _, _ = RD.round_table(B, o[None, :], LO + 1, CAP, CAP * np.maximum(y, 0), time_limit=30)
    else:
        <old floor + repair lines unchanged>
    W = {f'{x // 30},{x % 30}': int(w[t]) for t, x in enumerate(var) if w[t] > 0}

(`B` from `_setup` is the incidence over `var` = E minus the special cell; `cellmode == 'nonzero'` keeps the old path
because the forced cell is outside `var`.) The exact checks after the branch stay as they are.

## 3. Fewer tables for residual478 (cover mode) — needs a glue change

`round.py --mode cover` gives K tables for N cases plus `assign.json` (case → table). The current glue indexes the
table by the case (`cost := Q.T k`, `Q.NK = quad.length`), so K < N needs, in `glue()`:
- a literal `def tabL : List ℕ := [t_0, …, t_{N−1}]` (case k → table `tabL.getD k 0`) and
  `theorem htab : ∀ k < quad.length, tabL.getD k 0 < Q.NK := by decide +kernel`;
- `hcell`, `htot`, `allF` and the final `refine ⟨fun e => Q.T k …⟩` with `Q.T (tabL.getD k 0)` in place of
  `Q.T k`, `hlen : quad.length = Q.NK` replaced by `htab`;
- `wlist.txt` = the K cover tables (DIR/wlist.txt), not one per case.
How to produce the inputs from the kb (no new LPs: lp/<k>.json are reused):

    python3 -I tools/ag25/rounding/adapt.py residual478 work/kb/residual478/<id> prob.json
    python3 -I tools/ag25/rounding/round.py prob.json --out work/kb/residual478/<id>/rounding --mode cover --tau 40
    (large units: --group in parallel chunks, then --mode merge --src D0,D1,…; e70e: K 106 → 30)
    python3 -I tools/ag25/rounding/verify.py prob.json work/kb/residual478/<id>/rounding --dfs

## 4. Before any Lean compile

    python3 -I tools/ag25/rounding/verify.py PROB.json DIR --dfs      # exit 0 required

(all 360,905 closed sets from ag25.blocks(), every case margin ≥ 0 with exact integers, mc_gen DFS simulation).

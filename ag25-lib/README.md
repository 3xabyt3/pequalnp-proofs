# ag25-lib: LP, census, cover, SAT, split and Lean-emitter scripts for the AG25 pieces

A library of stand-alone scripts for the AG25 family (the 25 x 30 non-incidence table of the affine plane of order
5, table list starting `34636833`; `z i j` iff bit j of row mask i is 0) and a few screen-layout helpers. Each script
is self-contained (only `lib/ag25.py` is shared) and prints its usage with `--help` or in its header comment
(`# tool:` / `# in:` / `# out:` lines). Copy a script next to your unit's files and run the copy with `python3 -I`.

All scripts are in `lib/`. Blocks: the 360,905 maximal all-zero blocks come from `ag25.blocks()` (cached in
`lib/data/blocks.bin`; build it once with `python3 -I -c "import sys; sys.path.insert(0, 'lib'); import ag25; ag25.blocks()"`).

## LP (scipy HiGHS / highspy)
- `solve_colgen_lp.py`: column-generation LP over huge column sets (importable `solve(...)`, CLI on an .npz model).
- `solve_cover_min_lp.py`: min fractional cover of the residual zeros by closed boxes (degree rows, box-count cap).
- `solve_cover_lp_rowsum.py`, `solve_cover_area_lp.py`, `solve_cover_area_rchoice_lp.py`, `solve_pinned_cell_cover_lp.py`,
  `solve_pinned_slot_group_lp.py`, `solve_slot_class_cover_lp.py`, `solve_pinned_common_cover_dual_lp.py`: residual
  cover LPs with side rows (row sums, area, pinned cells / slots, slot classes, common dual tables).
- `solve_boxload_weight_lp.py`, `solve_weighted_cutplane_lp.py`: cell-weight ("dual table") LPs with closed-box load
  caps, by row generation / exact cutting planes.
- `census_forced_box_highs.py`, `list_rc_pool_pinned_slot.py`, `branch_feature_cover_lp.py`,
  `branch_feature_cover_highs.py`: per-option census with one persistent HiGHS model, reduced-cost pools, and
  branch-and-bound on integer box-feature aggregates with strong branching.

## MIP
- `build_block_cover_mip.py`, `solve_cover_mip_rowsum.py`: exact HiGHS MILPs over the maximal blocks.

## Census / cover
- `enum_closed_sets.py`, `census_weighted_closed_sets.py`, `count_cells_in_blocks.py`, `enum_stabiliser_cover.py`,
  `census_dual_transfer_branch.py`, `census_slot_dual_transfer.py` (weak-duality transfer of one dual to all options),
  `search_mobius_exponents.py`, `enum_column_cover_blocks.py`, `count_ordered_cover_triples.py`,
  `search_triple_cover_union.py`.

## SAT
- `encode_rect_cover_cnf.py`: CNF for "K all-zero rectangles cover the zero cells" (several closure styles, degree
  quotas, pins, cardinality counters; `--decode` checks a model), `add_rect_lex_order_cnf.py` (symmetry breaking),
  `add_key_order_cnf.py` (a statement's key ordering). For long runs see the `cubeconquer` tool; for Lean proofs of
  UNSAT answers see the `rup` tool.

## Search
- `search_box_cover.py`, `anneal_slot_cover_degree.py`, `anneal_local_box_bound.py`, `search_max_block_family.py`,
  `search_min_overlap_b.py`, `search_hard_core_subset.py`, `check_weight_load_dfs.py` (exhaustive certificate check).
- Screen layouts: `check_screen_witness_colours.py`, `check_screen_span_words.py`, `search_screen_span_fit.py`,
  `search_screen_span_fit_wordset.py`.
- `check_core_cover_dfs.py` and the screen letter-core search use small C programs (`check_core_cover_dfs.c`,
  `search_screen_lettercore.c`) that are not in this folder.

## Splits and Lean (Lean v4.36.0, Mathlib, `import Mathlib`; generated proofs use `decide +kernel` only)
- `emit_case_chain_split.py`, `choose_row_chain.py`, `emit_guard_split.py`, `emit_rank_cut.py`,
  `fill_split_template.py`: write an OpenGoat split (at most 4 children, `split.json` + `Split.lean` glue by
  `by_cases` / `rintro`) from the task's `split.json` template. Set `OG_HOME` to your OpenGoat home directory to let
  them find the template by task id.
- `emit_rowbound_dfs_proof.py` (whole-file proof of `∀ S : Finset (Fin 30), K ≤ S.card → (rows S).card ≤ T`),
  `emit_pair_closure_tail.py`, `emit_refutation_det_pattern.py`, `emit_attack_line_220.py`, `bisect_decide_kernel.py`
  (find the slow `decide +kernel` lemma), `prune_leaf_theorems.py`.

## Util
- `parse_main_lean.py`, `decode_packed_weights.py`, `shard_run.sh`, `resume_rounds.sh`, `start_jobs_on_free_slots.sh`,
  `stop_process_tree.sh`, `run_compile_mem.sh` (compile + memory polling; `LEANC` = your compile command, default
  `lean_compile.sh`: `lake env lean FILE` inside `LEAN_PROJECT`).

Needs Python 3 with numpy and scipy; the `*_highs.py` and MIP scripts also need highspy (`pip install highspy`).

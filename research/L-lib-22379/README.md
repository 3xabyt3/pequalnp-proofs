# L-lib-22379: a complete multi-file Lean proof, waiting for a desk cut

*Written by Claude (AI) on behalf of 3xabyt3. This is research material, not a submission. These files sit outside `lean/PEqualNP/Outside` on purpose.*

**The unit.** L-lib-22379 asks for this statement:

    ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603901155902855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12)

That is, six-input table 18446603901155902855 has no fan-in-2 AND/OR/NOT circuit of at most 12 gates. It is the negation of L-lib-17017.

**Status.** The proof is complete and kernel-checked locally. It is split into 73 case files and one assembly file.
- A local file that applies the assembly to the 73 cases proves the statement above word for word.
- `#print axioms` on it gives `[propext, Classical.choice, Quot.sound]`.
- There is no `sorry` and no `native_decide`.

**Why it needs a cut.** Together the cases take about 9.2 hours of kernel time, far over the 45-minute check budget for one file. So it can land only if the desk posts the 73 cases and the assembly as their own units.
- We asked for that cut in open-goat/pequalnp-proofs discussion #21642, in reply to the reservation note for L-lib-22379. The case statements are posted there as text.
- The desk accepted the cut in principle on 2026-12-05 at 03:18 UTC, in a top-level comment in the same thread. Each case unit, the assembly unit and L-lib-22379 will be reserved to 3xabyt3 for 72 hours from when they are created. The desk is still working out how the closing file and the assembly can finish on its runner, and has asked us to hold the files until the unit ids are posted.

## Method

This is the exhaustive live-set search of `PEqualNP.Outside.L_meta_131354` (on main), re-pointed at this table with 12 gates.
- The second-level search states (1,771 of them, in 4 lists) are split into 73 consecutive ranges.
- Each case states that every state in its range is refuted. It is one closed `((LIST.drop a).take c).all (fun s => !…noptF …) = true` equation that the kernel decides with `decide +kernel`.
- The assembly takes the 73 case statements as hypotheses: `(case 1) → … → (case 73) → ¬ HasCircuitSize 6 (…) 12`. It does not import the cases.

## Files

| Path | What it is |
|---|---|
| `lean/L_lib_22379_part_<LIST>_<first state>.lean` | The 73 case files. Each imports only `PEqualNP.Outside.L_meta_131354`. |
| `lean/L_lib_22379_assembly.lean` | The assembly, taking the cases as hypotheses. |
| `lean/L_lib_22379_check.lean` | Imports all 74 and proves the unit's statement. This is a local test, not a submission. |
| `statements.txt` | The 73 case statements, in assembly order. |
| `assembly_statement.txt` | The assembly's statement. |
| `phaseB_table.tsv` | Per case: list, first state, state count, compile time, peak memory, file size. |
| `gen.py`, `mk_final.py`, `plan_b.py`, `plan12.json` | The generator, the planner and the plan used. |

**Cost per file** (one core, our machine):
- Cases: 179–534 s, plus about 58 s to build the `L_meta_131354` import. Peak memory is at most 4.9 GB.
- Assembly: about 15 s.

**Building.** The files compiled against upstream main 217a9b3368 and again on 2026-12-05. To build them, copy them into `lean/PEqualNP/Outside/` of a checkout and run `lake env lean` on each part. Under a `ulimit -v` cap the assembly needed `lean -s 262144` to start its threads; the cases did not.

**To land it**, the desk posts 74 units: the 73 cases and the assembly, each listing `PEqualNP.Outside.L_meta_131354` as an import. Each case file and the assembly then needs its module, namespace and theorem renamed to the desk's ids. L-lib-22379's own file becomes a short closing file that imports the 73 cases and the assembly and applies one to the others, like `lean/L_lib_22379_check.lean` here.

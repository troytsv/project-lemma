# Frozen clean-orbit certificates

The archives cover cases 1–15. Case 0 has its separate, existing proof route. Each archive contains the exact marked layout plan, the small normalization catalogue and terminal source, and a nested compressed tree and binary hint tape for each conditional branch. The generated chunk Lean modules are rebuilt from these inputs and are absent from the archives. Case 4 keeps its original five conditional archive hashes.

The index pins the SHA-256 and byte count of each outer archive. Every plan also pins the inner branch SHA-256 values. A no-search thaw checks those digests, recomputes the expected physical base and ordered pool for each branch, and emits the corresponding Lean files and branch manifests.

The 15 archives total 17,852,212 bytes. They contain 228 rooted branches with 177,265 nodes and 32,091,541 rejection hints including their terminals. The 14 new cases completed in 559.63 CPU seconds. The complete archive index rehydrated 2,392 Lean source modules in 15.09 CPU seconds. Every source hash and inner archive matched the originally generated files.

## Rehydrate and assemble

From the workspace root:

```powershell
$tools = 'project-lemma/problems/002-cover-40-12-2/checkpoint4'
py -B "$tools/emit_marked_clean_orbits.py" --thaw-index "$tools/orbit-certificates/index.json" --output tmp/orbits-rebuilt
py -B "$tools/assemble_sample_orbits.py" tmp/orbits-rebuilt/case2/case2-clean-orbits.json tmp/orbits-rebuilt/case2
```

To rehydrate only one case, use `--thaw FILE --sha256 DIGEST --output DIR` with its entry in `index.json`. Rehydration requires Python and the generator modules. It does not need a native library or rerun the certificate search. Run the assembler for each case you want to build. Its geometry and assembly sources and each branch's manifest define the dependency order for Lean.

## Regenerate prospectively

The generator enumerates permutations preserving the five fixed rows and doubled colors. For each viable clean mask it emits one explicit column and row permutation taking it to its listed representative. It emits reject hints for raw clean masks that fail the unary test. A conditional branch fixes its representative, omits all earlier classes, and checks the full remaining candidate pool. The terminal covers the clean masks left over once the cardinality or a verified color bound is below the required clean count.

For a fresh prospective case, use `emit_marked_clean_orbits.py --case 2 --output DIR`. Optional `--native-row` and `--native-hints` use the local software in the [full-layout planner report](../full_color_tree_planner.md) and [hint generation report](../sample_hint_tapes.md). The original case 4 authoring path is documented in the [case 4 report](../emit_case4_clean_orbits.md). Use `--freeze DIR/case2 --output NEW.zip` to pack a completed case. An existing frozen archive is preserved if a new archive would differ.

These archives supply the inputs for kernel checking. Conventional replay and source regeneration alone do not establish the layout exclusion theorems.

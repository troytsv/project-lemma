# Resumable marked-layout hint certificates

The emitter supports case indices 0 through 15. It checks the JSON's layout index, physical fixed-row multiplicities, target, and complete ordered candidate pool against the catalogue before emitting source. Module names and theorem names use the layout index. Each root data module contains only the local base, pool, colors, ordered exceptions, target, and tape.

For each group of children, a chunk imports only its root data. It emits the tree and tape for every child and separately checks its `hintCheck` result with `decide +kernel`. The chunk proof uses the child's actual sparse pool. Child ordering in an assembly always matches the frozen tree, independent of which chunk supplies the child. An assembly imports its completed chunks, checks its local tape once, and combines the child results via `hintCheck_assemble`. The final assembly applies `empty_of_hints` and `no_layout_of_empty` to the full case.

The default workload cap is 100,000 hint queries per proof module, with up to eight children in a batch. The emitter recursively splits branches that exceed the cap individually. Module query counts are planning figures. Rejection tags and prefix lengths can make equal-size modules take different times to check.

## Create one full-layout archive

From the workspace root, generate one full tree in the compact JSON interchange format. Set the native library paths to the libraries built by the commands in the linked planner and hint reports. Omitting either native option selects its Python implementation. Leaving out the planner's `--lean` option avoids an intermediate monolithic tree. `--plan-hints` generates and independently replays the tapes in memory, so no monolithic hints module is needed.

```powershell
$tools = 'project-lemma/problems/002-cover-40-12-2/checkpoint4'
$case = 4
py -B "$tools/full_color_tree_planner.py" --case $case --native tmp/full-color-row.dll --seconds 75 --json "tmp/layout$case-tree.json"
py -B "$tools/emit_layout_hint_chunks.py" --case $case --tree "tmp/layout$case-tree.json" --plan-hints --native-hints tmp/hint-choice.dll --output "tmp/layout$case-chunks"
```

Steps to build the optional native libraries are in the [full-layout planner report](full_color_tree_planner.md) and [rejection tapes report](sample_hint_tapes.md). If an earlier run already has a hint Lean file, pass `--hints FILE` in place of `--plan-hints`. The planner and emitter only handle the selected layout.

## Regenerate and resume from frozen data

The archive contains the compressed tree JSON, per-node binary tapes, and parameters and SHA-256 digests. The tapes follow tree preorder. Each record has a four-byte little-endian length followed by its significant little-endian tape bytes. The tree supplies the arity. Keep the compact archive together with its expected digest and the generator code it was made with for publication-stage source regeneration.

```powershell
py -B "$tools/emit_layout_hint_chunks.py" --case $case --archive "tmp/layout$case-chunks/frozen-inputs.zip" --sha256 $digest --output "tmp/layout$case-rebuilt"
```

The command checks the archive hash when `--sha256` is supplied, checks both payload hashes, and regenerates all data and proof modules. It uses the chunk limits stored in the archive unless overridden. The case 4 prototype archive containing Lean hint literals is also accepted for migration. Rerunning the emitter does not rewrite byte-identical Lean sources.

Compile in `manifest.json` order using Lean 4.36 and the normal Project Lemma import paths. Add the generated directory or a separate OLean directory to `LEAN_PATH`. The two pre-existing dependencies are `TwentySampleHintAssemble` and `TwentySampleHintTransfer`. Build nested assemblies after their own dependencies. Resume from completed module outputs only when the source hashes and dependency OLeans match.

## Verified examples

The case 4 archive migrated to the compact format at 1,462,755 bytes. Rebuilding from it reproduced all 94 original Lean modules byte-for-byte, including 8 metadata modules, 78 check chunks, and 8 assemblies. The tree has 16,860 nodes and 2,687,905 queries. Seven of its 119 direct branch workloads exceed 100,000 queries individually, and the largest emitted proof module has 98,427. Start the case 4 build with `TwentySampleLayout4RootData`, then `TwentySampleLayout4Chunk00` for roots 54, 60, and 78. The final target `TwentySampleLayout4Assemble` declares `CoverForty.TwentySample.ColorTree.Layout4.noCase4`.

A case 5 scaffold used the actual eight-row physical base, the first eight members of its full candidate pool, and a two-node branch with seven valid rejection hints. Python replay and all three scaffold Lean modules passed. The scaffold checks only the restricted test pool. It emits no layout exclusion theorem. The full case 4 kernel queue was left to the separate verification run.

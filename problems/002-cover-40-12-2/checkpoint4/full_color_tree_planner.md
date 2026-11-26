# Full-layout color-tree pilot

Case 4 fixes masks `170, 212, 263, 537, 1121`, with `263, 537, 1121` doubled, and asks for 12 distinct additional rank-four rows. The initial pool contains all 286 four-sets of the 15 columns that meet every fixed mask and differ from all five. There is no required extra, omitted orbit, or other restriction on the extra rows.

The emitted tree uses the existing `TwentySampleColorTree.check` recursion. The planner filters each candidate pool, forms the compatible-pair graph, keeps up to the required number minus one independent classes, and visits every exception with the specified least-exception pool. A parent's exact pair tests supply the live singleton set for each child. A pair failure at a parent also remains a failure below that parent because all inequalities, coverage requirements, and triple violations persist as rows are added. Those two optimizations affect generation only. The checker can recompute all required tests from the emitted tree and raw pool. No symmetry or axis pruning is used.

The default Python numeric evaluator works on one element per physical copy. The optional native evaluator works on the same input. It is a planner optimization only. The successful native run cross-checked 24,895 of its calls against Python. The `--verify-python` mode reads a stored tree and independently mirrors the generic checker, with no native code or graph planning.

## Case 4 result

| Measure | Result |
| --- | ---: |
| Generation CPU seconds | 27.56 |
| Root live rows | 205 |
| Root compatible edges | 13,323 |
| Root exceptions | 119 |
| Tree nodes | 16,860 |
| Maximum depth | 6 |
| Native planner tests | 6,397,930 |
| Checker singleton tests | 1,017,106 |
| Checker ordered pair tests | 4,523,392 |
| Most checker tests at one node | 4,190 |
| Independent Python replay CPU seconds | 87.47 |
| Compact JSON source bytes | 3,406,837 |
| Generated Lean source bytes | 4,514,775 |
| Private Lean definitions | 2,892 |

The independent Python checker accepted the complete tree after 5,540,498 numeric tests, exactly the counted sum of the singleton and ordered pair tests. The Lean data is in `TwentySampleColorFull4Data.lean`, namespace `CoverForty.TwentySample.ColorTree.FullCase4`, with definitions `need`, `base`, `pool`, and `tree`. The emission splits larger subtrees into private definitions. Its measured SHA-256 is `e26a4cf130c27c6a522d6694373c9cc1ce8c7ac1026a6ec6e0c677c48c42b2bc`. This pilot does not evaluate the Lean term or prove the numeric domain bridge.

## Workload across all sixteen

Only case 4 generated a complete tree. A local root-only scan of all sixteen gave 286–289 raw candidates, 199–249 live candidates, and 12,104–19,670 compatible undirected edges. If each complete tree matched case 4, the batch would use about 7.4 planner CPU minutes and 23.3 Python replay CPU minutes. It would produce about 72 MB of Lean source with 88.6 million checker tests. This estimate assumes equal per-layout costs. Differences in branching below the root could dominate both generation and replay.

## Replay

From the workspace root, the native build below matches the installed 32-bit Windows Python and uses the compiler and linker distributed with Lean 4.36. The pure Python planner can also run by omitting `--native`.

```powershell
$dir = 'project-lemma/problems/002-cover-40-12-2/checkpoint4'
$bin = '.tools/lean-4.36.0-windows/bin'
& "$bin/clang.exe" --target=i686-pc-windows-msvc -ffreestanding -mpopcnt -O3 -c -o tmp/full-color-row.o "$dir/full_color_row_test.c"
& "$bin/lld.exe" -flavor link /dll /noentry /machine:x86 /out:tmp/full-color-row.dll tmp/full-color-row.o
py -B "$dir/full_color_tree_planner.py" --case 4 --native tmp/full-color-row.dll --seconds 75 --json tmp/full-case4.json --lean tmp/TwentySampleColorFull4Data.lean
py -B "$dir/full_color_tree_planner.py" --verify-python tmp/full-case4.json --seconds 140
```

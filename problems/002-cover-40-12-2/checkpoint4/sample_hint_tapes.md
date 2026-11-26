# Rejection hint tapes

The generator reads the existing split Lean pilot trees or a complete full-layout JSON tree. It emits a Lean `Hints.node` with one natural-number tape and the child hints in tree order. For each node it records omitted pool members first, then the unequal unordered pairs in each color in position order. Child pools use the declared live order, which is the flattened colors followed by the root exceptions. The child keeps all nonexception rows and all exceptions strictly greater than its chosen row.

Each byte is `4 * position + tag`. The tag order is disjointness, excess charge, column load, and the triple-row failure. The planner prefers the first available tag in that order and its first physical row or column. The tape encodes bytes least significant first and uses a hexadecimal Lean natural literal. Omitted high zero bytes still read as zero.

The Python replay separately reconstructs each query by indexing the classes. It reads the packed tape with shifts, checks each byte against the corresponding rejection predicate, and follows the sparse child pools. It checks tree shape, child counts, and that no nonzero bytes follow the last query. The optional native generator proposes hints only. The replay uses no native code. The root-54 native and pure-Python outputs have identical SHA-256 digests, including when the native run reads the existing Lean tree instead of rebuilding it.

| Tree | Nodes | Hints | Disjoint | Excess charge | Column load | Triple | Max hints per node | Lean source bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Root 54 | 30 | 3,966 | 1,195 | 2,638 | 0 | 133 | 593 | 8,725 |
| Root 2352 unrestricted | 649 | 75,964 | 29,457 | 43,473 | 0 | 3,034 | 780 | 169,224 |
| Root 928 unrestricted | 1,269 | 163,487 | 54,375 | 105,358 | 0 | 3,754 | 790 | 379,977 |
| Full layout case 4 | 16,860 | 2,687,905 | 836,835 | 1,756,421 | 0 | 94,649 | 2,063 | 6,017,863 |

The root pilot modules are `TwentySampleHints54Data`, `TwentySampleHints2352Data`, and `TwentySampleHints928Data`. Their public definitions are `hints54`, `hints2352`, and `hints928` under `CoverForty.TwentySample.ColorTree.Pilot`. Full case 4 remains provisional at `tmp/TwentySampleHintsFull4Data.lean` under `CoverForty.TwentySample.ColorTree.FullCase4` as `hints`. It used 6.52 CPU seconds to generate the hints and 13.45 CPU seconds including the independent replay. The case 4 packed tapes use 2,668,978 bytes after dropping their high zero bytes. The tests and results here are conventional; they do not evaluate Lean's `hintCheck`.

For separate kernel checks of case 4, the top tape uses the original raw pool and any direct child tape uses the sparse child pool just described. Give each direct child a remaining target of eleven and prepend its chosen root to the physical base. Split tree and tape terms in the same child order. Feeding a dense-checker child pool would change the tape query order.

## Replay commands

```powershell
$root = 'project-lemma/problems/002-cover-40-12-2'
$bin = '.tools/lean-4.36.0-windows/bin'
py -B "$root/checkpoint4/sample_hint_tapes.py" --controls
py -B "$root/checkpoint4/sample_hint_tapes.py" --pilot54 --lean "$root/formal/TwentySampleHints54Data.lean"
& "$bin/clang.exe" --target=i686-pc-windows-msvc -ffreestanding -mpopcnt -O3 -c -o tmp/hint-choice.o "$root/checkpoint4/sample_hint_choice.c"
& "$bin/lld.exe" -flavor link /dll /noentry /machine:x86 /out:tmp/hint-choice.dll tmp/hint-choice.o
py -B "$root/checkpoint4/sample_hint_tapes.py" --tree-lean "$root/formal/TwentySampleColorPilot2352Data.lean" --native tmp/hint-choice.dll --lean "$root/formal/TwentySampleHints2352Data.lean"
py -B "$root/checkpoint4/sample_hint_tapes.py" --tree-json tmp/002-full-case4.json --native tmp/hint-choice.dll --lean tmp/TwentySampleHintsFull4Data.lean
```

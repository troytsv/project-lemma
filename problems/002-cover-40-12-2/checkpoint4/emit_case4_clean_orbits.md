# Case 4 clean-orbit certificates

Case 4 fixes the five masks `[170,212,263,537,1121]`, with 263, 537, and 1121 doubled. The catalogue identifies 79 raw clean candidates, each meeting all three doubled masks in exactly one coordinate. Of those, 67 pass the unary row test against the physical fixed base. It records a rejection hint for each of the other 12. For each viable mask, it supplies one explicit column and line permutation taking the mask to the representative of its orbit. The column and line permutations act from old to new indices and preserve the marking.

The six classes, in branch order, are:

| Representative | Orbit members |
| ---: | --- |
| 432 | `432,456,676,706,1164,1170` |
| 928 | `928,960,1416,1424,1666,1668` |
| 1920 | `1920` |
| 2092 | `2092,2098,2100,2122,2124,2130,4140,4146,4148,4170,4172,4178,8236,8242,8244,8266,8268,8274,16428,16434,16436,16458,16460,16466` |
| 2352 | `2352,2376,2596,2626,3084,3090,4400,4424,4644,4674,5132,5138,8496,8520,8740,8770,9228,9234,16688,16712,16932,16962,17420,17426` |
| 6273 | `6273,10369,12417,18561,20609,24705` |

A branch fixes its representative as present and assumes every member of the preceding classes is absent. Its pool is the full ordered case 4 pool, with the representative and those earlier classes removed. The target is 11 further physical singleton rows. The terminal instead takes the original eight-row fixed base, the six masks of the final clean orbit as its entire pool, and a target of six. All unrooted pairs of these masks pass the row test. Once the terminal's sole exception 6273 is chosen, the pair 10369 and 12417 fails. The terminal tree needs one hint.

| Representative | Earlier masks omitted | Pool size | Nodes | Hint queries | Lean modules | Frozen archive bytes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 432 | 0 | 285 | 1,431 | 264,102 | 13 | 122,359 |
| 928 | 6 | 279 | 958 | 140,011 | 11 | 75,497 |
| 1920 | 12 | 273 | 741 | 78,903 | 11 | 51,512 |
| 2092 | 13 | 272 | 604 | 79,467 | 9 | 52,839 |
| 2352 | 37 | 248 | 87 | 15,282 | 7 | 10,692 |

The five archives total 312,899 bytes. Each branch manifest records its literal pool, earlier masks, physical base, timings, source hashes, and archive digest. The combined JSON contains the exact catalogue and terminal input. Independent Python replay verified all 577,765 branch hints and the terminal hint. Re-emitting the first archive reproduced all 13 of its Lean modules and the archive byte-for-byte. No large Lean check was run.

## Generation and interfaces

From the workspace root:

```powershell
$script = 'project-lemma/problems/002-cover-40-12-2/checkpoint4/emit_case4_clean_orbits.py'
py -B $script --output tmp/002-layout4-orbits --native-row tmp/002-full-color-row-test32.dll --native-hints tmp/002-hint-choice.dll --seconds 60
py -B $script --archive tmp/002-layout4-orbits/orbit432/frozen-inputs.zip --output tmp/002-layout4-orbits-reemit
```

See [the full-layout planner](full_color_tree_planner.md) and [hint generation](sample_hint_tapes.md) for the optional DLL build commands. Omitting the native options uses the Python evaluators.

`TwentySampleLayout4CleanOrbitData` imports `TwentySampleOrbitCatalogue` and exposes `rawClean`, `rejected`, `classes`, and `normalizations : List OrbitMove` under `CoverForty.TwentySample.CleanOrbit.Layout4`. For each of the first five representatives, compile the modules in that folder's manifest order. The final `TwentySampleLayout4Orbit<rep>Assemble` exposes `empty : EmptyPacking 11 base pool` under `CoverForty.TwentySample.ColorTree.Layout4Orbit<rep>`. The terminal's analogous `empty` has target six.

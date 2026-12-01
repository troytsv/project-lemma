# Replaying the order-242 results

The source release includes the six pinned Problem 007 proof modules, all 014 Lean sources, both C11 finite searches and the polygon witness check. The Lean toolchain and Mathlib are external dependencies. The commands below run from the problem directory in the repository or the extracted sources ZIP.

## Physical witness and conventional finite searches

```sh
python3 -B checks/check_witness.py
for name in check_normalized check_windows; do
  cc -O2 -std=c11 -Wall -Wextra -Werror "checks/$name.c" -o "/tmp/$name"
  "/tmp/$name"
done
```

The polygon check acts on all 121 vertices. For each of the 242 symmetries $g$, it counts the selected elements $b$ for which $gb$ is selected. It checks a right translation of the 24-element basis and individually deletes each of its 24 elements as a negative control.

The prefix search visits possible lifts in residue order. Once a difference fibre has three repeated entries its remaining entries cannot cover all digits, since each fibre has exactly two surplus pairs. The second program enumerates complete first-fibre histograms and the compatible cyclic sequences of successive high-digit differences. At prime 7 each search finds ten complete normalized families. At prime 11 each finds zero. The second program verifies that it visited 18 histograms and 1,300 sequences at prime 7, and 50 histograms and 8,527,680 sequences at prime 11.

## Lean kernel and theorem audit

Install Lean 4.36.0 and its matching Lake executable, then run these commands in the problem directory.

```sh
cd formal
python3 -B replay.py --sources-only
lake exe cache get $(python3 -B replay.py --cache-modules)
python3 -B replay.py
```

For an existing cache, supply `--packages /path/to/.lake/packages` to the last command. A Lean binary can be supplied using `--lean /path/to/lean`. The replay checks dependency revisions against `lake-manifest.json`, verifies each vendored file against its SHA-256 pin, and builds 144 modules serially into empty storage. It uses a fresh Lean process with one worker for each module. The finite calculation is split over 115 modules. Each covers at most 128 grid positions in at most four kernel reductions, each covering at most 32 positions. The proofs join to cover the entire interval `[0,14641)`.

The repository publication gate verifies the exact types of all ten named theorems against separately defined propositions and reports the transitive axioms of each theorem and its specification. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. The final pass message requires every compile step and the theorem audit to succeed. The source-only command checks file and contract inventory.

The Linux workflow uses Lean's 4,800 MB allocation limit and records the maximum individual process RSS reported by GNU time. The separate span checker enumerates small cyclic point sets, checks the forced two-gap distances, and derives the six order-242 length bounds from the two inequalities in the paper.

```sh
python3 -B checks/check_span.py
```

[Problem 007 source provenance](upstream007/README.md)

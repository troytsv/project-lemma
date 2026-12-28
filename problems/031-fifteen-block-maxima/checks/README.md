# Reproducing the fifteen-block result

Start in `problems/031-fifteen-block-maxima` of the unpacked source archive. Keep its top-level `tools` directory in place. The paper gives the argument, including the finite calculation on pages 14–16. The following checks can be run separately.

## Block lists and five weights

Use Python 3.10 or later with assertions enabled. Both programs use only the standard library.

```sh
python3 -B checks/designs.py
python3 -B checks/quints.py
```

[designs.py](designs.py) expands each membership pattern of multiplicity $m$ into $m$ distinct points. For each label it collects a block, tests its size and lists the pairs in it. It checks the constructions for capacities 2 through 50, including one complete period from 27, against 238,954 pairs in aggregate. The period step adds 81 points and 24 places to each block. The proof for all capacities uses that step.

The program checks the archived examples, compares the printed construction rules with the data in the Lean sources, and tries small changes.

- Deleting any block in the two sixteen-block constructions loses at least 55 pairs on 57 points and at least 126 on 87 points.
- For each fifteen-block construction with one place moved, take a point out of the largest block and put any available point into the smallest. All 738 choices on 57 points miss at least eight pairs, and all 1,674 choices on 87 points miss at least three. These tests concern just these examples. The impossibility theorems allow all blocks to change.
- A four-element pattern is *compatible* if it meets every positive pattern. The program tries all 1,365 four-element sets at ratio $77/23$ and on both sides of the $87/26$ hypothesis in the perturbed family. [Below78.lean](../formal/Below78.lean) proves the example for every integer parameter $t\ge61$.

[quints.py](quints.py) reconstructs Table 5 with integer arithmetic. It reduces the 220 multisets of three edges on five vertices to seven representatives by checking all vertex permutations. Each representative has 21 ways to distribute zero, one or two extra hits. The system has five quint weights and the excess mass as variables. Its constraints are given on pages 14–15. Eliminating equalities first and pairing lower with upper bounds next gives an exact feasibility test. A surviving system may choose different weights in different forbidden-pair tests.

| Stage | Number of graph and hit combinations left |
| --- | ---: |
| Initial | 147 |
| Weight equations and inequalities | 21 |
| At least one triple at full load | 10 |
| Avoid each single unrepeated pair | 4 |
| Avoid each choice of two | 0 |

The interval example on page 16 passes the weaker check. With one extra hit, an incident triple can use either all its cost or none of it. Enforcing those two possible sums is essential to this calculation.

## Lean proof

Use Lean 4.36.0 with Lake and the [pinned library revisions](../formal/lake-manifest.json). In Bash, starting in the problem directory, run

```bash
cd formal
mapfile -t libraries < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' ./*.lean | LC_ALL=C sort -u)
lake exe cache get "${libraries[@]}"
lake env python3 -u -B replay.py
cd ..
```

The first two commands inside `formal` select the twenty imported Mathlib modules and obtain their dependencies. [replay.py](../formal/replay.py) builds all 82 local modules in dependency order with one compiler at a time and warnings treated as errors. Its output directory is temporary. Add `--output PATH` for a new directory to keep.

The verifier compares [Statement.lean](../Statement.lean), the [25 exact propositions](../formal/theorem-contracts.json) and the actual Lean declarations. It audits transitive axioms across the local proof, permitting only `propext`, `Classical.choice` and `Quot.sound`. Then each [changed proposition](../formal/changed-types.json) must fail at its intended type comparison. A missing import or syntax error fails the test.

### Where the proof enters the original problem

- **Theorem 1 and Corollary 2.** [Spectrum78.lean](../formal/Spectrum78.lean) gives the two directions from an indexed family of blocks. `from_thirteen` proves the maximum for every $k\ge13$. `least_start` characterizes all starting capacities $K$ as precisely $K\ge27$. `spectrum` excludes just four capacities from its domain. [Lower78.lean](../formal/Lower78.lean) gives the constructions and [Boundary78.lean](../formal/Boundary78.lean) the two exclusions. The 87-point equality analysis ends in [Final.lean](../formal/Final.lean).
- **Theorem 3.** [Minimum78.lean](../formal/Minimum78.lean) proves that 16 is the least size of a set of distinct blocks of the required size. [TransferOne78.lean](../formal/TransferOne78.lean) prescribes the changed cardinality of every block. [Patterns78.lean](../formal/Patterns78.lean) realizes the multiplicities on actual point sets.
- **Theorem 4.** [Shape78.lean](../formal/Shape78.lean) discards zero weights, scales the capacity to 78 and returns the completed grid in the original family of labels. It requires the eight chosen rows to have positive weight. The ninth need not occur. The contradiction uses [Normalize.lean](../formal/Normalize.lean) and [Scored78.lean](../formal/Scored78.lean) to reduce the support under the hypothesis that no such eight exist. [Price78.lean](../formal/Price78.lean) and [Sharp78.lean](../formal/Sharp78.lean) treat degree four among nine linear rows and the boundary at $10/3$.
- **Theorem 6.** [ExactGrid78.lean](../formal/ExactGrid78.lean), [Endpoint78.lean](../formal/Endpoint78.lean) and [Below78.lean](../formal/Below78.lean) separate compatibility at the threshold from forced occurrence strictly above it.
- **The last five weights.** [Rank78.lean](../formal/Rank78.lean) forces five quints in the ten-row case. [Graph47.lean](../formal/Graph47.lean) classifies the repeated meetings. [Conclude78.lean](../formal/Conclude78.lean) applies the seven proofs by inequalities in `Arith0.lean` through `Arith6.lean`. These use selected forbidden pairs and do not import the Python counts or any solver output.

### The two earlier exclusions

The proposition `claim_small_inputs` in [Statement.lean](../Statement.lean) is an implication. Its two premises are exactly the following results, with arbitrary indexed blocks of size **at most** the capacity.

1. No fifteen blocks of size at most 12 cover all pairs of 40 points. See [Paper 002, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.4) and [`PublicationSpec.noFifteen` in the verified source](https://github.com/troytsv/project-lemma/blob/cover-40-12-2-v2.0.0/problems/002-cover-40-12-2/formal/PublicationSpec.lean). The [supplemental hosted check](https://github.com/troytsv/project-lemma/actions/runs/46665682010) verified the tagged mathematical source after the original workflow was interrupted. See the [exact-source receipt](https://github.com/troytsv/project-lemma/blob/a32923bfb13d3ef5fb7a68602e737f4d77d69818/problems/002-cover-40-12-2/hosted-exact-source-receipt.json). [Clone78.lean](../formal/Clone78.lean) also uses this exclusion for capacities 3 and 6 by making four or two copies of each point.
2. No fifteen blocks of size at most seven cover all pairs of 23 points. See [Paper 027, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/cover-23-7-2-v1.0.0) and [`claim_exclude_fifteen`](https://github.com/troytsv/project-lemma/blob/cover-23-7-2-v1.0.0/problems/027-cover-23-7-2/Statement.lean).

Those proofs belong to their own releases. This build checks the implication from the two statements. Neither is a premise of the theorem from capacity 13 onward or of the exact answers on 57 and 87 points.

## Manuscript and data

To rebuild the paper without replacing the distributed PDF, use XeLaTeX, BibTeX and Latin Modern. Start in the problem directory.

```sh
mkdir manuscript-build
cp paper/*.tex paper/references.bib manuscript-build/
cd manuscript-build
export SOURCE_DATE_EPOCH=1798459200 FORCE_SOURCE_DATE=1 TZ=UTC
xelatex -no-shell-escape -halt-on-error paper.tex
bibtex paper
xelatex -no-shell-escape -halt-on-error paper.tex
xelatex -no-shell-escape -halt-on-error paper.tex
cd ..
```

With `pypdf==7.1.1` and `pypdfium2==5.15.2`, run `python3 -B paper/readback.py`. [The reader check](../paper/readback.py) reads the distributed PDF twice, reconstructs the three coverings of Table 3, checks the other tables, the interval example and the rendered grid, and compares the theorem text and link destinations. To check where the links land, follow the reference to Table 3 on page 5. All three column headings on page 6 should be visible. From pages 16 and 17, the links to Table 5 should return to its header on page 15.

[originals.json](originals.json) preserves the block and point numbering of the following lists, transcribed into one JSON file. The Lean construction tests regroup points by the blocks containing them.

- Daniel M. Gordon, [La Jolla Coverings Repository v1.2.1](https://doi.org/10.5281/zenodo.24119701), `covers.json` entries for $(19,6,2)$, $(58,17,2)$ and $(55,16,2)$, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The first is listed as a random greedy covering. The second is Flavio Perona’s. Fourteen patterns in the third, by Jan de Heer and Steve Muir, are reweighted for 89 points.
- Arhan Canli, [Quantavane](https://quantavane.com/results/coverings/c-70-21-2/), [70-point block list](https://github.com/arhancanli/quantavane-covering-records/blob/main/coverings/C_70_21_2_15.txt), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The script checks a permutation of the block labels. [Prior work](../PRIORITY.md) gives the related records and earlier bounds.

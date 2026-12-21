# Reproducing the covering calculation

Run these commands in `problems/027-cover-23-7-2` inside the source archive. Keep the archive's `tools` directory in place for the formal checks.

## Sets and two tests for completion

Use Python 3.10 or later, with assertions enabled. These checks need only the standard library.

```sh
python3 -B checks/controls.py
python3 -B checks/verify.py
python3 -B checks/regenerate.py
```

1. [controls.py](controls.py) tests all pairs directly in the block lists. It tries deleting each of the 16 blocks, then checks the union of blocks 11 and 14 in Table 1. It also rebuilds the four partial coverings on page 6. Their 15 blocks have size seven and they miss 28, 32, 19 and 27 pairs, respectively. All the misses are between points occurring at least five times.
2. [verify.py](verify.py) runs both algorithms on pages 3–4 and checks the integer inequalities on pages 5–6. Add `--direct` to omit the inequalities and their data. [rows.py](rows.py) generates layouts and checks proposed identifications by literal permutations. [complete.py](complete.py) allows a high row to repeat. A small positive test requires a repeated row. A second test preserves the loads but makes two rows disjoint.
3. [regenerate.py](regenerate.py) recomputes the prices with [separate.py](separate.py) and the relabellings with [links.py](links.py). It compares the result with all 568 lines of [prices.jsonl](prices.jsonl), 29 Lean index files and [Proof.lean](../formal/Proof.lean). It writes no proof files.

| Points in four blocks | Layouts | Candidate rows | Recursive calls | Completions found |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 459 | 4,975 | 35,318 | 0 |
| 11 | 93 | 1,910 | 7,507 | 0 |
| 12 | 15 | 1,662 | 3,698 | 0 |
| 13 | 1 | 1,638 | 703 | 0 |

Each line in the price file has the form `[f, columns, deletions, final]`. The columns are the 15 membership codes of Algorithm 1. A deletion is `[X, price]`, with the block indices of one candidate in `X`. In any price the first entry is the cost per point and the next 15 entries are the costs per place in blocks 0 to 14. For a deletion, subtract one copy of the proposed row from the demand, then test every surviving candidate meeting it, including another copy. An impossible row is deleted permanently. The final price applies to the whole demand and all survivors.

The fourth line is the example in Figure 1. Table 4 lists lines 4, 37, 69 and 472 in that order. These are the only layouts needing conditional deletions. The controls try omitting, repeating and corrupting a deletion. They also check two inequivalent layouts that have the same preliminary colours.

## A separate starting point

With Clang and a C11 library, run

```sh
clang -std=c11 -O3 -Wall -Wextra -Werror checks/independent/seven.c -o seven
python3 -B checks/independent/cross.py ./seven
```

[centres.py](independent/centres.py) fixes a block containing as many four-appearance points as possible. Their additional shared blocks give paths, cycles and isolated triples as on page 6. There are 56 starts. [seven.c](independent/seven.c) tries further low rows off that block in decreasing order of their masks. Among identical adjacent columns it uses the higher bit first. Exchanging those columns preserves all earlier rows, and one may take the lexicographically largest decreasing sequence among equivalent completions. Any violation of this rule would increase that sequence after exchange and reordering.

This search retains more copies of the same layout. It tests 5,688 layouts in 152,529 completion calls. [cross.py](independent/cross.py) uses the first program's permutation test to check afterwards that these map onto exactly the same 568 classes. The C search itself reads neither the prices nor the Lean proof.

## Lean proof from the source archive

Install Lean 4.36.0 with Lake and use the committed [manifest](../formal/lake-manifest.json). The first command below the directory change fetches the required upstream library objects. Run the two commands in order.

```sh
cd formal
lake exe cache get Mathlib.Data.Finset.Card
lake env python3 -u -B replay.py
```

[replay.py](../formal/replay.py) builds all 46 modules in a new temporary directory, one at a time, with warnings treated as errors. Add `--output PATH` for a new directory to keep. It verifies all eight [exact propositions](../Statement.lean) against [theorem-contracts.json](../formal/theorem-contracts.json) and the declarations. It audits every compiled declaration for transitive axioms, allowing only `propext`, `Classical.choice` and `Quot.sound`. Each [changed proposition](../formal/changed-types.json) must fail at the intended type comparison.

- [Padded.lean](../formal/Padded.lean) fills shorter blocks to seven. [Direct.lean](../formal/Direct.lean) encodes the resulting covering. Bit *j* of a row says that the point belongs to block *j*. The first *n* rows occupy *n* consecutive 16-bit fields.
- [Book.lean](../formal/Book.lean) defines the evidence that no covering can extend a layout. At each of 5,304 nodes the checker must handle both possibilities. The low rows could end here, or another low row could follow.
- [Meter.lean](../formal/Meter.lean) proves that the bit tests include the possible rows of any covering. [Pricing.lean](../formal/Pricing.lean) excludes a final layout using the prices. The formal check permits some extra high rows through full blocks. A price of −500 on each full block leaves the target total unchanged. The checker still tests all row inequalities.
- [Choice.lean](../formal/Choice.lean) shows that if a further low row is needed, some relabelling chooses an allowed one. The check of the 42,438 extensions uses explicit swaps. An equality of preliminary colours is never a proof of equivalence.
- [Answer.lean](../formal/Answer.lean) combines the empty-layout exclusion with the [literal coverings](../formal/Literal.lean). [Tests.lean](../formal/Tests.lean) exercises missing extensions, incorrect relabellings, missing candidates and invalid price arguments.

The kernel proof uses the integer inequalities. The recursive call counts and the alternative C calculation are reproducibility checks. Neither Python nor a solver supplies a theorem as an assumption.

## Manuscript and data

To rebuild the paper, start in the problem directory, then run XeLaTeX and BibTeX with Latin Modern fonts available. These commands use a fresh directory and leave the distributed PDF intact.

```sh
mkdir manuscript-build
cp paper/paper.tex paper/references.bib manuscript-build/
cd manuscript-build
export SOURCE_DATE_EPOCH=1797811200 FORCE_SOURCE_DATE=1 TZ=UTC
xelatex -no-shell-escape -halt-on-error paper.tex
bibtex paper
xelatex -no-shell-escape -halt-on-error paper.tex
xelatex -no-shell-escape -halt-on-error paper.tex
cd ..
```

With `pypdf==7.1.1` and `pypdfium2==5.15.2`, run `python3 -B paper/readback.py` on the distributed PDF. [The script](../paper/readback.py) reads both block lists, checks the worked layout, figure and partial coverings, and verifies the internal and external link targets.

[blocks.json](blocks.json) contains the three capacity-seven pair coverings for 22, 23 and 24 points from Daniel Gordon's [La Jolla Coverings Repository, v1.2.1](https://doi.org/10.5281/zenodo.24119701), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The lists retain the archive's numbering and order. The Lean examples subtract one from each point label and use indices starting at zero. The example with a larger block places the union first. The 24-point list is a neighbouring check only.

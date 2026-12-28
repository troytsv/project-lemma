# Reproducing the graph and proof checks

Work from the directory containing [the paper](../paper/paper.pdf), [Statement.lean](../Statement.lean) and the `formal` directory. Keep the rest of the source archive in its original relative locations. Use Python 3.11 or later with assertions enabled.

## Graphs, labels and tables

```sh
python3 -u -B checks/verify.py
```

[verify.py](verify.py) uses the standard library. It constructs ten graphs from edge rules, checks a nonzero integer weight at each vertex and a zero neighbour sum in each row, verifies the generator permutations on every neighbour set and computes their orbits on vertices and unordered edges. Distinct degrees separate the two sides in these examples. Once the displayed permutations attain the required orbits, no extra automorphism can merge them or any of the three edge types. The program also checks cell preservation for each of the nine examples built here.

A nonzero minor modulo a prime is nonzero over the rationals. A modular rank one below the order, together with the given integer vector, therefore proves the real kernel assertion for that particular graph. For composite indices and index three the program uses direct row reduction. At other prime indices $n$, it checks the simultaneous shift on every physical row, chooses a prime field with a primitive $n$th root, and adds ranks in all $n$ character spaces. These spaces give a direct sum because the powers of that root are distinct. Two examples are checked a second time by direct reduction.

| Indices | Construction | Checks |
| --- | --- | --- |
| 3 | Conjugation by even permutations of five letters, with matchings on the left | Reconstructs the 51 vertices and compares the resulting offsets, masks, opposite labels and motions with the Lean data. |
| 5, 9, 15 | Four steps on a prime or odd product | Includes repeated and distinct odd factors. |
| 7, 43, 11, 239, 443 | A step from one part to the other | Reconstructs the four rows of Table 2, including the degree examples. A part swap with the required index negation omitted fails the edge test in every case. |
| 167 | Points and pairs from [Paper 029](https://github.com/troytsv/project-lemma/releases/tag/nut-graph-orders-v1.0.0) | Checks the 2,839-vertex example. The proof in this paper excludes every compatible cell system at that order, independent of the displayed generators. |

Two altered graphs have explicit defects. A different right relation on the 51 vertices gives a null vector with zero entries. Filling all pairs of labels in a four-step example makes two neighbour sets identical. Parameter checks recover the 31 initial tuples of Section 4.1, both apparent exceptions of Section 4.2 and the 17 balanced degree cases of Section 7. Each of three weakened slope tests admits a spurious set of parameters. None of those parameter tuples is asserted to describe a graph.

## Lean proof from the source archive

Use Lean 4.36.0 and Lake with the committed [manifest](../formal/lake-manifest.json). The first command after entering `formal` selects the directly imported upstream modules. Fetching their pinned dependencies may require network access. Use Bash for this example.

```bash
cd formal
mapfile -t libraries < <(sed -n 's/^import \(Mathlib\.[[:alnum:]._]\+\)$/\1/p' ./*.lean | sort -u)
lake exe cache get "${libraries[@]}"
lake env python3 -u -B replay.py
```

[replay.py](../formal/replay.py) checks source coverage before building all 15 modules, one at a time with warnings as errors. It uses a new temporary directory. To keep the objects, add `--output PATH` with a directory that does not yet exist. The dependency path must contain no project objects. The sources include adapted portions of the graph definitions, prime and product constructions and label calculations from Papers 006 and 029. No objects from those proofs are required.

The [inventory](../formal/theorem-contracts.json) contains 38 exact propositions. The replay checks the declarations against these types, the [statement sheet](../Statement.lean), and the transitive axioms of every project declaration. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. All 38 [changed propositions](../formal/changed-types.json) must fail at the specified type comparison. A missing import, a timeout or a syntax error fails this control.

The [archive check](audit_exact_archive.py) is for a Git checkout with the release tools. It requires the full revision, tag and packaged assets and verifies the PDF, checksums and Git membership before extraction. With a hosted receipt it also verifies the exact list of source hashes, declaration counts and all theorem and proposition reports. Replaying the extracted proof itself needs no Git checkout.

## Manuscript

Rebuild with XeLaTeX, Latin Modern and BibTeX in a new directory.

```sh
mkdir manuscript-build
cp paper/paper.tex paper/references.bib manuscript-build/
cd manuscript-build
export SOURCE_DATE_EPOCH=1798459200 FORCE_SOURCE_DATE=1 TZ=UTC
xelatex -no-shell-escape -halt-on-error paper.tex
bibtex paper
xelatex -no-shell-escape -halt-on-error paper.tex
xelatex -no-shell-escape -halt-on-error paper.tex
```

With `pypdf==6.21.4` and `pypdfium2==5.13.0`, run `python3 -B paper/readback.py` from the problem directory. The [script](../paper/readback.py) checks the complete normalized text for agreement between the two readers, compares the statements, six tables, examples and limits with separate expectations, and verifies the link targets. Each table link must land just above its caption. On a grayscale rendering the script checks all six edges of Figure 1 and the gaps between the long edge on the right, the ring around 5 and the digit 1. Eight changes per text reader and a false row swap in the figure must be rejected. These layout tests are specific to the distributed 17-page PDF.

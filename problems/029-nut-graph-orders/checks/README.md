# Reproducing the graph and proof checks

Start in `problems/029-nut-graph-orders` in the extracted source archive. Keep the top-level `tools` directory beside `problems`. Each command block below starts in the problem directory. The table of [claims and proofs](../PUBLICATION.md) gives page numbers and formal names through the statement inventory.

## Graphs, labels and tables

Use Python 3.10 or later on a little-endian system with two-byte unsigned shorts. The [checker](verify.py) uses only the standard library. Leave assertions enabled.

```sh
python3 -u -B checks/verify.py
```

To run selected tests, append one or more names. For example, `python3 -B checks/verify.py catalogue small disjoint` checks the tables and the small examples first.

- `catalogue` reads all three tables from the manuscript and matches their assignments to the formal lists. Products of label sizes and degrees give the balances, orders and exclusions. The two unused cycle rows demonstrate overlapping methods. All 66 entries are distinct odd products of two different primes. There are 25 multiples of 17.
- `small` checks the four neighbour lists in Figure 1 and reconstructs the earlier 35-vertex example. Replacing disjointness by meet in the 25-vertex graph gives rank 25 modulo 31. The original graph in `disjoint` has rank 24.
- `pilot` exercises the meet rule on seven points. A further drop in rank modulo five illustrates why one small modular rank alone need not give the real nullity.
- `target` constructs **all 2,839 vertices and 391,680 unordered edges**. It checks the integer null vector, rank 2,838 modulo 31, each generating permutation on every edge, and the vertex and edge orbits. The vertex counts are 2,295 and 544 at degrees 256 and 360. The internal, mixed and other internal edge counts are 220,320, 146,880 and 24,480. Distinct degrees prevent larger automorphism groups from merging these classes. The program recovers all 17 point fibres and the 136 endpoint pairs from the actual adjacency rows.
- `false` preserves the order, degrees, orbit counts and weights of the preceding example. The two identical columns described on page 9 yield a second null vector. The graph fails the kernel test.
- `halves` includes the four-point failure, the regular example on 180 vertices and two further regular examples. It tests separation by opposite neighbourhoods even when the induced graphs are isomorphic.
- `labels` checks the binary subspaces, signs and polar relations. `coupled` checks all three simultaneous-sign sets, with one fewer and one extra multiplicative translate as controls. For 119,467 it generates every allowed step, two entire adjacency rows and the 1,238 by 1,238 matrix on block constants. Its rank modulo 31 is 1,237.
- `geometry` reconstructs the 85 isotropic planes by reduced row echelon form and the 136 quadratic forms by field arithmetic. It checks the 11,560 incidence bits, five pairs of permutations and the distance and predecessor bytes from the searches on page 12. A second generating set reaches the same 1,700 and 10,200 directed internal edges and 1,360 flags before labelling. It tests two entire adjacency rows on 86,683 vertices and rank 220 modulo 31 on the 221-dimensional space of fibre constants. Removing a flag breaks the required sums.

In an integer matrix a minor nonzero modulo 31 is nonzero over the reals. Thus rank one below full, together with a nonzero real null vector, proves nullity one. The packed row calculation keeps each entry in a separate 16-bit lane, using $1024=1$ modulo 31. Small examples are also checked by scalar elimination. For the large exceptional orders the auxiliary ranks concern **only** the reduced matrices. The paper and Lean proof justify reduction of the full equations.

## Lean proof from the source archive

Use Lean 4.36.0 and Lake with the committed [manifest](../formal/lake-manifest.json). The first command after entering `formal` selects the directly imported upstream modules. Fetching their pinned dependencies may require network access. Use Bash for this example.

```bash
cd formal
mapfile -t libraries < <(sed -n 's/^import \(Mathlib\.[[:alnum:]._]\+\)$/\1/p' ./*.lean | sort -u)
lake exe cache get "${libraries[@]}"
lake env python3 -u -B replay.py
```

[replay.py](../formal/replay.py) checks source coverage before building all 74 modules, one at a time with warnings as errors. It uses a new temporary directory. To keep the objects, add `--output PATH` with a directory that does not yet exist. The dependency path must contain no project objects. Six modules from [Problem 006 v1.0.5](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-19n-v1.0.5) are included as source and rebuilt here.

The [inventory](../formal/theorem-contracts.json) contains 53 exact propositions. The replay checks the declarations against these types, the [statement sheet](../Statement.lean), and the transitive axioms of every project declaration. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. All 53 [changed propositions](../formal/changed-types.json) must fail at the specified type comparison. A missing import, a timeout or a syntax error fails this control.

The [archive check](audit_exact_archive.py) is for a Git checkout with the release tools. It requires the full revision, tag and packaged assets and verifies the PDF, checksums and Git membership before extraction. With a hosted receipt it also verifies the exact list of source hashes, declaration counts and all theorem and proposition reports. Replaying the extracted proof itself needs no Git checkout.

## Manuscript

Rebuild with XeLaTeX, Latin Modern and BibTeX in a new directory.

```sh
mkdir manuscript-build
cp paper/paper.tex paper/references.bib manuscript-build/
cd manuscript-build
export SOURCE_DATE_EPOCH=1797811200 FORCE_SOURCE_DATE=1 TZ=UTC
xelatex -no-shell-escape -halt-on-error paper.tex
bibtex paper
xelatex -no-shell-escape -halt-on-error paper.tex
xelatex -no-shell-escape -halt-on-error paper.tex
```

With `pypdf==6.21.4` and `pypdfium2==5.13.0`, run `python3 -B paper/readback.py` from the problem directory on the distributed PDF. The [script](../paper/readback.py) checks both text extractions, all 66 assignments and every parameter row. It reads the four neighbourhood lists from separate regions of Figure 1 and checks destination pages and external addresses. It rejects deliberate changes to the text. It expects the 15-page layout of this edition.

## Comparison with the journal

These two historical checks are optional. Supply the [version of record](https://doi.org/10.7151/dmgt.2634) separately. Its SHA-256 digest is `a0fcc78fd2de90fe417e8c517f8373b1e9a12a5a5e22f53551fbc923e69075b5`. It is not redistributed.

```sh
python3 -B paper/readback.py --journal /path/to/article.pdf
python3 -B checks/verify.py figure /path/to/article.pdf
```

The first compares the 66 orders with Table 5 on printed page 814. The second reconstructs the earlier graph from the 35 vertex centres and 160 edge paths in Figure 3 on page 815. It requires separated nearest endpoints and compares all 1,225 adjacency entries. A swap of two pair assignments preserves the degrees but breaks the disjointness rule. Neither comparison is a premise of the mathematical proof.

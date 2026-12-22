# Reproduction guide

Use the extracted source archive with its original directory structure. From the problem directory containing [Statement.lean](../Statement.lean) and [the PDF](../paper/paper.pdf), use Python 3.11 or later with assertions enabled. The graph checks need only the standard library.

## Finite checks on the original graphs

```sh
python3 -u -B checks/verify.py
```

[verify.py](verify.py) builds each undirected edge once. It checks the degrees, both kinds of neighbour count, the full integer kernel vector and the action of every generator on every neighbourhood. It computes orbits on vertices and unordered edges. In the nine positive graphs the one-dimensional kernel forces every automorphism to preserve the two absolute values of the profile. The two vertex orbits and three edge orbits attained by the generators are therefore the full orbits. The three negative graphs just illustrate the generator action.

A nonzero minor modulo a prime proves the corresponding lower rank bound over the reals. The examples use prime fields with sufficiently many distinct roots of unity. After checking every row under a cyclic translation of one coordinate of length $d$, the code restricts the adjacency matrix to each of the $d$ character spaces. In a space with character $z^j$, each row at coordinate zero uses the weight $z^{jk}$ for a neighbour at coordinate $k$. The resulting ranks add by invertibility of the Vandermonde matrix on the $d$ distinct roots. For orders at most 225 the code also reduces the full adjacency matrix directly. Integer kernel vectors on disjoint supports prove the upper bound for each rejected graph.

| Order | Check |
| ---: | --- |
| 27, 81 | Degree-six construction on two odd cycles, including equal factors. |
| 125 | Theorem 4 with $h=q=r=5$. Coprimality is unnecessary. |
| 225 | At $r=9$ the steps $(3,4)$ work, while $(4,2)$ give three independent kernel vectors. This catches a test using only modulus nine or requiring matching signs. |
| 1,445 | Three successful pairs in Example 5, plus five kernel vectors for $(1,1)$. Recompute both distances after relabelling and compare the actual neighbour sets with Figure 1. |
| 1,155 | Theorem 6 with $B=1$ and $w=11$. Replacing the multiplier two by one produces eleven independent kernel vectors. |
| 3,885 | Theorem 6 with $B=2$ and $w=37$. Degree twelve, with both signs of a multiplier in the subgroup. |

The last two families use $h=3$, $q=5$, $r=7$ and $(t,b)=(2,1)$. The arithmetic checks compare direct counts with the prime product for odd $r$ from 1 to 105. They also count the residue classes underlying $384/1001$ and $2/15$. The limit arguments are in the paper and Lean proof.

## Proof from source

Keep the publication checker modules under `tools/skills/project-lemma-publication/scripts` at archive root. Use Lean 4.36.0 and Lake with the committed [manifest](../formal/lake-manifest.json). Fetching the pinned upstream libraries may need network access. The following commands use Bash.

```bash
cd formal
mapfile -t libraries < <(sed -n 's/^import \(Mathlib\.[[:alnum:]._]\+\)$/\1/p' ./*.lean | sort -u)
lake exe cache get "${libraries[@]}"
lake env python3 -u -B replay.py
```

[replay.py](../formal/replay.py) checks source coverage and uses an empty build directory, one compiler at a time. It rejects existing project objects on the dependency path. Add `--output PATH` with a new directory to retain the results. The [independent specification](../formal/NutDegreeSpec.lean) imports no project proofs. It defines the graph, exact orbits, existence, pairwise nonisomorphism and sampling conditions.

The replay checks all project declarations for dependence only on `propext`, `Quot.sound` and `Classical.choice`. It compares each proof with its exact [prescribed proposition](../formal/theorem-contracts.json) and the [statement sheet](../Statement.lean). Every one of the 41 [changed statements](../formal/changed-types.json) must be rejected at its intended proposition comparison. An unrelated compiler error, a timeout or acceptance of any altered claim fails the check.

## Manuscript

To rebuild with the Tectonic TeX bundle in a new directory, start at the problem root. The command below requires a populated Tectonic cache. The bundle includes BibTeX and Latin Modern.

```sh
mkdir manuscript-build
cp paper/paper.tex paper/references.bib manuscript-build/
(cd manuscript-build && SOURCE_DATE_EPOCH=1797811200 tectonic --only-cached --untrusted --keep-logs paper.tex)
```

For the distributed PDF use `pypdf==6.21.4` and `pypdfium2==5.13.0`.

```sh
python3 -B paper/readback.py
```

The [PDF checks](../paper/readback.py) compare the complete normalized text from both engines, metadata, internal destinations, external link targets, theorems, examples and qualifications. The graph check reads the vertex labels and samples the strokes of the drawing in grayscale. Eighteen altered readings and a wrong mixed step in the figure must fail. The positions are specific to this 12-page edition.

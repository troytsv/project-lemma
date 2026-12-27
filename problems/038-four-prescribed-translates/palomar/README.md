# Four prescribed translates

Which rows can we keep if the union of their translates must have exactly twice as many elements as there are rows? A row indexed by x is the set x + T. The same sum may occur in several rows.

Let S and T be finite subsets of an abelian group. In each of S and T we require x + z = 2y to imply x = y = z. This also tests x = z. In a group of exponent two, testing only triples of distinct elements would impose no restriction.

## Three statements

1. **Classification.** Suppose S is nonempty and T has four elements. Both progression conditions and |S + T| = 2|S| hold together exactly in the following situation. Two nonzero directions a and b have order three and a ≠ ±b. The shifts are a translate of {0, a, b, a+b}. In every occupied coset of the nine-element subgroup they generate, the rows of S form a translate of {a, −a, b, −b}. The occupied cosets obey the same progression test in the quotient.
2. **Recovery.** For at least four shifts, test whether T is such a square. On failure return the empty set. On success mark the sums that occur just once, then simultaneously discard every row containing a mark. The retained set R satisfies |R + T| = 2|R| and contains every subset of S with that equality. This includes the empty input.
3. **Strict tests.** For exactly four shifts put n = |S| and Δ = |S + T| − 2n. Let m₁ count sums occurring once before deletion. Either 5m₁ < n or 20Δ < n forces the square and a nonempty R. At most m₁ rows are discarded. The cross and quotient conditions here apply to R. The original S can occupy a progression of cosets, as in Example 9 of the paper.

Each sum z has one representation for every shift j for which z − j belongs to S. This explains the column count in the algorithm and the ordered-pair count in the conclusions. A square can be recognized by trying its origin and two adjacent vertices in T. No search through the ambient group is required.

## Two checks by hand

In the plane over the field of three elements, let C consist of the four nonzero points on the axes and let Q = {0,1} × {0,1}. With rows C and shifts Q each point except (2,2) occurs twice. All four rows remain. The corresponding difference family was already known. See [the comparison with earlier work](https://github.com/troytsv/project-lemma/blob/0fe031875f84046be911b56271ce86ff1241be3f/problems/038-four-prescribed-translates/PRIORITY.md).

Testing for a square matters. For the integer sets S = {−88, −7, 1, 2, 102} and T = {0, 1, 10, 100}, the sums of row 2 also occur in rows 1, −7, −88 and 102 respectively. Each other row contains a unique sum. Filtering alone would keep row 2, which makes four sums instead of two. The shift test correctly returns the empty set. See [the finite control](https://github.com/troytsv/project-lemma/blob/0fe031875f84046be911b56271ce86ff1241be3f/problems/038-four-prescribed-translates/formal/RecBoundary.lean). The [reader examples](https://github.com/troytsv/project-lemma/blob/0fe031875f84046be911b56271ce86ff1241be3f/problems/038-four-prescribed-translates/checks/README.md) include the same test with the rows translated by −2.

## Scope and reproduction

The three entries follow [Theorems 2 and 3 and Proposition 10](https://github.com/troytsv/project-lemma/blob/0fe031875f84046be911b56271ce86ff1241be3f/problems/038-four-prescribed-translates/paper/paper.pdf). They do not cover every assertion in the paper. In particular the three-shift bound, the separate quantitative gaps, the exact count of representations at equality and the sharpness examples have no separate target here.

The [challenge](Lemma038Comparator/Challenge.lean) imports only mathlib. It spells out the three claims over a type with an abelian group structure and decidable equality, with one intentional proof placeholder per claim. The [solution](Lemma038Comparator/Solution.lean) uses explicit group and equality arguments to apply the original proofs from [FourEquality](Lemma038/FourEquality.lean), [RecRecover](Lemma038/RecRecover.lean) and [RecMain](Lemma038/RecMain.lean). It uses 70 [source modules](https://github.com/troytsv/project-lemma/tree/0fe031875f84046be911b56271ce86ff1241be3f/problems/038-four-prescribed-translates/formal), with module headers and local imports adjusted. The two entry modules declare the same names and should be built separately.

With Lean 4.36.0 and the dependencies from the included Lake manifest, run these commands from this directory.

```sh
lake build Lemma038Comparator.Challenge
lake build Lemma038Comparator.Solution
```

The [configuration](comparator.json) permits the standard axioms propext, Quot.sound and Classical.choice. After building the modules, compare the theorem statements and verify the solution proofs separately. See [the original statements](https://github.com/troytsv/project-lemma/blob/0fe031875f84046be911b56271ce86ff1241be3f/problems/038-four-prescribed-translates/Statement.lean), [provenance](formalization.yaml) and the [MIT licence for the proof sources](../../../LICENSE). The paper and original research documentation are [CC BY 4.0](https://github.com/troytsv/project-lemma/blob/0fe031875f84046be911b56271ce86ff1241be3f/LICENSING.md).

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, formalized them in Lean, wrote and ran the checks, drafted the paper and prepared this comparison. Gemini Neon reviewed an earlier version of the manuscript for mathematics and presentation.

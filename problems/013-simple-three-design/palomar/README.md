# Block intersections in simple 3-(16,7,5) designs

[Theorem 5, p. 4](https://troytsv.github.io/project-lemma/papers/013/paper.pdf#page=4) · [Challenge](Design013Comparator/Challenge.lean) · [Solution](Design013Comparator/Solution.lean) · [Sources and credit](formalization.yaml)

Choose distinct seven-element subsets of a sixteen-point set, with each triple contained in exactly five of the chosen subsets. Counting triples gives 80 blocks. Can one block be turned into another by exchanging a single point?

Theorem 5 rules out every such exchange. Different blocks meet in at most five points. Their symmetric difference therefore has at least four points, so deleting any common set of at most three points keeps them distinct. The theorem applies without a symmetry assumption. Existence of a design remains open.

## Proof

Suppose two blocks share a six-point set. Each block adds one endpoint to those six points. The other eight points lie outside their union. Group the remaining 78 blocks according to how many of the six shared points they contain.

[SixProfiles](Design013/SixProfiles.lean) derives four possibilities for the layer and endpoint counts up to exchanging the endpoints. The restrictions on counts through the eight outside points eliminate all four. [NoSix](Design013/NoSix.lean) combines the exclusions and proves the deletion consequence.

The Challenge uses a finite set of blocks to impose simplicity. Its only mathematical inputs are the block sizes and the triple counts. Both conclusions refer to the original blocks on the sixteen labelled points. The comparison covers Theorem 5. The paper also studies halving under a specified group action and fractional completions separately.

## Replay and credit

With Lean 4.36.0, run `lake exe cache get` and `lake build` here. The Challenge intentionally leaves its one exercise open. The Solution imports the complete fifteen-module proof of Theorem 5 and has no proof holes.

Troy Valiyaparampil directed the investigation. OpenAI Codex developed the arguments, wrote the Lean proofs, drafted the paper and prepared this package. See the [source discussion](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/013-simple-three-design/PRIORITY.md) for classical block intersection methods and the scope of the literature search. Historical priority is uncertain.

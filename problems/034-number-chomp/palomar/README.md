# PSPACE-Hardness of Chomp on Numerical Semigroups

We give a polynomial reduction from Node Kayles on finite loopless undirected graphs to Chomp on numerical semigroups given by full gap tables. On every constructed board, the first player wins exactly when the first player wins Node Kayles, and in that case the least positive element is a winning opening. The proof allows arbitrarily large openings. The Lean theorem bounds the length of the canonical table and the total charge of a single program that writes it. Interpreting the cost on a sequential machine and applying Schaefer’s theorem give PSPACE-hardness outside Lean.

Theorem 1. For a graph with n vertices and e listed edges, let J be the scale defined there. Every even m ≥ 80J gives multiplicity m and conductor c = m + 54J, with m < c < 2m. The table has c bits, starting at zero, with ones marking gaps. At m = 80J one fixed program writes all 134J bits with total charge polynomial in n + e.

A node choice removes the chosen vertex and its neighbors. In Chomp the player who takes zero loses. A safe move takes a positive remaining element x and removes all remaining y with y − x in the semigroup. A won opening means the next player loses on the survivors. No size cap is imposed on the opening. The proof encodes the graph in a two-level game after the proposed opening. A separate defense against all other openings pairs the infinite tail and uses omitted offsets to control the parity of additional upper points.

Isolates count towards n. The edge list can be empty and can repeat an undirected edge. Each pair consists of distinct vertices in range. With no vertices, Node Kayles has no move and the construction gives no winning opening. For any such graph, put

- k = n + 10e and t = (k + 1)² + (k mod 2) + 10,
- N = 100(4t + k + 17) and J = 50 · 65536 · ((4N + 4)⁵² + 1).

No polynomial time claim in n + e alone is made for arbitrarily large supplied m. The unrestricted winner problem has no PSPACE upper bound proved here. The result concerns the full gap table, with true bits marking gaps and every index past the last bit included in the semigroup.

[Challenge](Lemma034Comparator/Challenge.lean) states the joint result with one intentional proof hole. [Solution](Lemma034Comparator/Solution.lean) supplies the encoder. The checked declaration is `Lemma034Comparator.reduction`.

The comparison asks for one encoder satisfying the released explicit-reduction, even-gap-words and length contracts together. The witness is Chomp.Loom.tableOf. The graph input counts all vertices, including isolates, and lists pairs of distinct in-range endpoints. At m = 80J the length bound has degree 104. Each program call incurs a unit charge plus its input and output volumes and the charges of its subcalls. Section 9 interprets this bound on an ordinary sequential machine outside Lean. The PSPACE-hardness consequence also uses Schaefer’s external theorem. The equivalence of the two opening tests is specific to the constructed boards, as Example 2 shows.

The Solution supplies the released encoder as the common witness for the even-gap-words, length and explicit-reduction statements. The independent Challenge combines those three specifications. The selected files use module headers and public imports. The only additional visibility changes concern nine definitions in Twill, Reed and DrumRows.

The development uses Lean 4.36.0 and Init. From this directory run `lake build Lemma034Comparator.Solution` to check the proof and `lake build Lemma034Comparator.Challenge` to elaborate the independent specification. The latter emits the expected warning about its proof hole.

The proof sources are under the [MIT license](../../../LICENSE). The [preprint](https://github.com/troytsv/project-lemma/releases/tag/number-chomp-v1.0.1) is licensed separately under CC BY 4.0. The solution uses only propext, Quot.sound and Classical.choice. Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, formalization, checking programs and paper, and prepared the comparison. Gemini Neon reviewed the mathematics and presentation of the earlier draft. No human has both checked and understood any part of this contribution. No human peer review is claimed.

The comparison reuses the proof package of version 1.0.0, including its Lake version. The published 1.0.1 revision changed the exposition and kept the Lean sources unchanged.

[Article](https://troytsv.github.io/project-lemma/papers/034/) · [Released code](https://github.com/troytsv/project-lemma/tree/b7ccb43e7fccdee978743e1d7c8420664664981d/problems/034-number-chomp/formal) · [Provenance](formalization.yaml)

# Uniqueness at the First Mills Number on Fourteen Vertices

Give positive weights to distinct subsets of fourteen vertices, with every two subsets intersecting. The load of a vertex is the total weight of its incident subsets. When every load is at most one and the total weight is (23/7), must the weighted family be Barker’s construction?

Yes. One permutation of the vertices carries the entire support and all weights to Barker’s construction. The same result holds for probability distributions with vertex loads at most (7/23). For integer multiplicities, a positive integer (k) gives total mass (69k) and every vertex load (21k). The equality cases are exactly the positive integral replications of the Barker family, up to permutation. [Paper 017 v1.0.0](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0)

The [Challenge](Mills017Comparator/Challenge.lean) presents the incidence model, Barker’s fourteen patterns, and four independent exercises. The [Solution](Mills017Comparator/Solution.lean) proves the corresponding literal propositions using the supplied 22-module release proof. The [four original contracts](theorem-contracts.json) give the published declaration names and exact types.

Use the pinned Lean 4.36.0 toolchain and Lake manifest. Run `lake build` from this directory and `lake comparator --config comparator.json` in a Comparator-supported environment. The official Palomar preflight evaluates the exact hosted snapshot. [Formalization metadata](formalization.yaml) · [Attribution](ATTRIBUTION.md) · [Palomar preflight protocol](https://submit.palomar-registry.org/llms.txt)

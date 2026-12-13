# Seven statements for six-row zebra paths

The [Challenge](Zebra024Comparator/Challenge.lean) imports only Mathlib. In the physical board a legal step has squared Euclidean length 13. A path has no repeated cell. Its length counts visits, including the first. The [Solution](Zebra024Comparator/Solution.lean) proves the seven [statements](theorem-contracts.json) independently of the Challenge.

Theorem 1 gives the attainable lengths on either orientation and the sharp onset at width 14. Theorem 2 specifies the marked visits and the endpoints of the sole marked-to-marked step by row class. Theorem 3 injects words of strip choices into ordered paths. This is a lower bound, with no quotient by symmetry.

Use Lean 4.36.0 with the pinned Lake manifest. Run `lake build` here and use [comparator.json](comparator.json) with Lean Comparator. The seven exercises in the Challenge are intentional. The proof modules contain no gaps.

The [source edition](https://github.com/troytsv/project-lemma/tree/b0020a5b3e365cf05c36d78ba23f7b1672213ff6/problems/024-six-row-zebra-paths) includes the manuscript, drawings and independent path checker. The module port adds public imports and exposed sections and renames the private helper in Path to Zebra.zebraDistance. [Formalization metadata](formalization.yaml) records the earlier work, authorship and use of OpenAI Codex. The code is MIT licensed. The article is available separately under CC BY 4.0.

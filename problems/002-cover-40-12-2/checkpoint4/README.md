# Fourth checkpoint · The last two multiplicity cases

25 November 2026, local research record. The exact value of C(40,12,2) remains **15 or 16**. In a fifteen-block cover at most **one** rank-four membership pattern can occur twice, and **20 through 23** points have rank four. At 23 exactly one pattern is doubled. The preceding checkpoint allowed four doubled patterns and 26 rank-four points. “Rank four” means the point belongs to exactly four blocks.

## Classes eliminated

Select twenty of the rank-four points, retaining both copies of every doubled type. Two enumerations checked the possibilities for two, three and four doubled types. They use different choices of symmetry representatives and different branching orders. The layered search only needed conditions on the selected twenty points. Those conditions remain necessary when the cover has additional rank-four points. [Reduction and marking proofs](MARKED-SUPPORTS.md)

| Doubled patterns | Cases in the layered check | Twenty-point selections passing initial excess tests | Selections passing the final low-point tests |
|---:|---|---:|---:|
| 4 | Three possible core geometries | 11,508 | 0 |
| 3 | Forty markings of four five-line representatives | 9,528 | 0 |
| 2 | Nine marked classes, including one eliminated by parity | 6,574 | 0 |

The counts refer to the specified labeled searches within marked representatives. They are **not counts up to isomorphism of twenty-point sets**. Replaying the second implementation gives the same exclusions. The positive control omitting the final tests admits an explicit low selection. The original sixteen-block witness again covered all 780 pairs in the independent family verifier. [Four-pattern output](four-completions.jsonl) · [Three-pattern output](three-independent.jsonl) · [Two-pattern output](two-independent.jsonl) · [Positive control](positive-control.jsonl)

## Consequences in the remaining cases

* An exchange preserving block sizes gives a forest on heavily intersecting pairs of blocks. Counting the high points supported on this forest excludes populations above 23 once the duplicate bound is applied. In any forest of block pairs sharing eight or more points there are at most five edges, or four edges when the rank-four population exceeds twenty. Lean checked the final arithmetic implication. [Forest proof and population calculation](EXCHANGES.md) · [Lean statement](ForestSlots.lean)
* The distinct rank-four vectors have distinct subset sums. Therefore in **any sixteen distinct types**, some singleton spends at least four of its five units of intersection excess on the other fifteen. The previous pivot lemma needed twenty distinct types. The new pivot holds in all seven remaining population/multiplicity cases and supplies at least four successive pivots even in the smallest case. [Exchange and rank proof](DISSOCIATION.md)

## Prior work and next decision

* **Primary objective.** Searches under the exact parameters, pair coverings, repeated elements and excess graphs returned no fifteen-block witness or applicable universal lower bound of sixteen. The known sixteen-block design and previously audited family values remain the comparison. The same-day [registry and historical audit](../checkpoint3/NOVELTY.md) records the unread Todorov and Mills sources and repository access gaps. The full family classification and its priority remain unresolved.
* **Earlier structural methods.** Greig, Li and van Rees already used an excess budget of five to exclude three points of frequency four in the same four blocks, in their thirteen-block problem (Section 5). The same six-versus-five count excludes triple multiplicity here. Credit that counting argument as established. Their parameter-specific intersection theorems concern thirteen blocks. We found no theorem there implying the new single-duplicate bound. [Full paper, Section 5](https://citeseerx.ist.psu.edu/document?doi=539c8208e8dd780a564e2d51f800037bbce9bbbe&repid=rep1&type=pdf) · [Publisher](https://utilitasmathematica.com/index.php/Index/article/view/419)
* **Emerging claims.** Equal-sum support reduction, dissociated subsets, the signless-Laplacian kernel argument and forest charging have established antecedents, cited in the two proofs. The applications to these fifteen-block parameters are promising contributions with uncertain priority. The earlier [bipartite audit](../checkpoint3/NOVELTY.md) identifies the X2Y model, classical rectangle results and an AI-assisted two-rectangle lemma; none of the sources reviewed establishes the exact nine-versus-ten divisibility criterion for arbitrary subsets. No substantial new bipartite computation was needed here. [Scaled theorem](../checkpoint2/bipartite/SCALED-COVERS.md)
* **Continue within a bounded checkpoint.** Use the sixteen-type pivot together with the five-unit budget to classify its neighbors up to permutations of the four pivot coordinates. The pivot spends four or five units, leaving at most one unit for higher-rank points. First test the smallest population with no duplicates and the smallest with one duplicate. Retain promising partial supports for constructive completion; verify any full witness directly on all pairs. The reduction covers the branches that duplicate-based searches no longer distinguish. If it produces neither a significant obstruction nor viable construction candidates, reassess against the shortlisted simple 4-(13,6,6) design.

## Reproduction and cost

Run from this directory with Node.js and Python 3.10 or later, without Python optimization. The proof searches below terminate on exhaustion. A surviving selection produces an error in exclusion mode.

```text
python -B anchors.py
python -B two_marks.py
python -B forest.py
python -B audit.py
node check_layers.mjs 20 0 --low-only
node check_layers.mjs 20 0 --low-only --d=3
node check_layers.mjs 20 0 --low-only --two-catalogue
node verify_four.mjs anchors.json 20
node verify_four.mjs three-anchors.json 20
node verify_four.mjs two-linear.json 20
python -B ../verify_checkpoint.py
```

The saved layered receipts used `--complete`, which also enables a higher-rank test after all low checks. Its entry count was zero in all three experiments. The `--low-only` switch makes the low-point conclusion directly testable. The supplementary 21-point and time-limited exploration files document search development. A timeout contributes no exclusion. For Lean, set LEAN_PATH as in [the project replay](../formal/replay.ps1) and execute `lean -j1 -DwarningAsError=true ForestSlots.lean` with the pinned Lean 4.36.0/mathlib environment. The proof uses propext, Classical.choice and Quot.sound. The full reductions and enumerations have ordinary mathematical proofs and executable replays; they have no end-to-end Lean formalization.

The six main marked and layered runs took about **444 process CPU seconds** (7.4 minutes). The extra population tests, positive control, search development, replays and Lean runs bring estimated total local CPU use to **roughly 12–15 minutes**. This is an estimate because the exploratory commands did not share one aggregate meter. No rented resources were used. [Discovery feedback](discovery-feedback.json)

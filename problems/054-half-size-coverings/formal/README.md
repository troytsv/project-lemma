# How to check the half-size covering bounds

Start with [the exact statements](../Statement.lean). Each proposition has the proof name just above it. For a contract such as `near-lower`, find `claim_near_lower`. The [inventory](theorem-contracts.json) specifies the 46 types independently of the proof declarations. All proof names start with `BinaryCover`.

## Three different counts

* `Bound v k t b` means that **every** finite set of $v$ people admits a family of at most $b$ distinct subsets of size exactly $k$ that covers all its $t$-subsets. On a particular set the predicate is `Serves`. Evaluating a universal bound on `Fin v` and transporting a family by a bijection give the usual covering number interpretation.
* `Budget v k t E` asserts the existence of a system with separate allowances for repairing each oversized row. The normal group has order $2^t$. The response to each person is additive in the normal, with values in $\mathbb F_2$. Each of the two sides for every nonzero normal is charged one block before repairs. Coincident sides are still charged separately. The **additional** allowances sum to at most $E$.
* `Nearby v k t b D` counts an actual cover with at most $b$ distinct blocks. A block counts as an edit if no nonzero normal of the chosen system has that block as a whole side. At most $D$ edits are allowed. The system need not have distinct columns or distinct rows. No row is required to survive. Dropping a row costs nothing and one new block may help arbitrarily many rows.

The main comparison uses $v=g2^m$, $k=v/2$, $t=m+g-1$. In the construction one may choose any nonnegative $a$ with $2^a$ dividing $g$. The unrestricted theorem `dyadic` holds for $g\ge3$, $m\ge g+3$. Its excess $E$ is measured from $2^{t+1}-2$. The bound in `baseline` starts at $2^{t+1}$. For $r=\lfloor t/64\rfloor\ge\max(2g,g+40)$, the upper and lower contracts `near-upper` and `near-lower` use the same cap $2^r$. Substitution gives cubic order for fixed $g$ under this restriction. More generally, the scaled lower bound reads $g(b-(2^{m+g}-2))\ge324(2^{g-1}-g)r^3$. For $g\ge3$ the factor $2^{g-1}-g$ is between $2^{g-1}/4$ and $2^{g-1}$. Once $r\ge\max(2g,g+40)$, $r$ and $t$ differ by bounded factors. The resulting upper and lower bounds have absolute constant factors in this whole range. The order of the unrestricted excess remains open.

## Proof map

The locations below refer to the subjects of the manuscript sections. Some contracts expose intermediate inequalities used in several proofs.

| Topic | Contracts | Proof and definitions |
| --- | --- | --- |
| Half-size lower bound and numerical comparison | baseline, example-lower, half, strict-half, link | [HalfBlocks](HalfBlocks.lean) takes a point of small degree. [CubicCover](CubicCover.lean) keeps four links before using the strict inequality. |
| Upper bound and finite choices | dyadic, group-choice, disjoint, transfer, example-plan, example-upper | [CubicCover](CubicCover.lean) chooses the dimensions and group sizes. [RowBudget](RowBudget.lean) turns exceptional rows into a plan. |
| Binary coordinates and covered sets | single-group, exceptions, row-size, through | [BinaryGroups](BinaryGroups.lean) bounds the number of zero slopes using a field and an injective linear map. [RowBudget](RowBudget.lean) uses a collision to put each target in a row. |
| Local repairs | one-omission, local-cover, join, inflate | [LocalCovers](LocalCovers.lean) includes the seven-point calculation and combines the five components. |
| Realization with few new blocks | realize, realize-dyadic, ordinary | [Realization](Realization.lean) bounds the number of blocks outside the system by $3E$, including the cost of padding short sides. |
| Separate lower bound | missing, local-price, moment, price-sum, separate, example-charge | [HalfBlocks](HalfBlocks.lean) sums the point inequalities twice, [HalfMoments](HalfMoments.lean) counts agreements, and [RowBudget](RowBudget.lean) sums over nonzero normals. [CubicCover](CubicCover.lean) evaluates the price at strength 13. |
| Extending targets inside a row | free, capture | [RowSpan](RowSpan.lean) halves the number of agreeing equations at each free insertion and extends to a maximal free set. |
| Size and selection estimates | wrong-size, hull, short-hull, advance | [HullSize](HullSize.lean) includes both equations for the zero normal in the hull calculation. |
| Sharing | balance, meeting, packing, prefix, retain | [RowPairs](RowPairs.lean) separates the sets of blocks close to different rows. After the first choices, every free continuation in the row still has a close block. |
| Cost in distinct blocks | heavy, energy-share, actual | [EditCost](EditCost.lean) uses two batches of choices and the squared deviations of the large rows. |
| Shared lower and upper bounds | edits, shared, near-lower, near-upper | [Paper054](Paper054.lean) sets $s=18r$, $j=12r$ and checks the parameters needed on both sides. |

The finite conclusion is $16402\le C(4096,2048,13)\le18174$. The separate price $377$ concerns a sum of allowances. The shared lower bound requires $t\ge64$ and gives no such estimate at $t=13$. See the [worked examples](../verification/README.md). The formal proof needs no covering tables, search results or external certificates.

## Replay and trust

Follow [the replay instructions](../README.md#replay-the-finite-proofs) with Lean 4.36.0 and the nine package revisions in [lake-manifest.json](lake-manifest.json). The [source map](sources.json) pins the proof modules, direct imports, verification inputs and shared referee code. The Python programs adapt the isolated build and readers from [Paper 051](../../051-selecting-rotations/formal/README.md).

1. [The build](buildproof.py) compiles the twelve local modules in order with warnings as errors. Only the upstream libraries may supply cached objects. The [driver](replay.py) checks the statement sheet, invokes the repository referee on both forms of the propositions and audits every compiled proof module.
2. [ClientExact](audit/ClientExact.lean.in) applies the results at fixed parameters. [Model](audit/Model.lean.in) expands the coverage, price, response and edit predicates. The driver also asks the Lean kernel to compare each exact type and [one change per type](alterations.json). [WrongExact](audit/WrongExact.lean.in) and [WrongBudget](audit/WrongBudget.lean.in) must produce the [sixteen specified mismatches](audit/rejections.txt). Rejecting a changed type shows only that the proof does not have that type.
3. [Inventory](audit/Inventory.lean.in) reads declarations from the compiled environment. [The evidence checks](evidence.py) reconstruct dependencies, compare axiom sets with the referee and require 59 paths through proof bodies. All 46 contracts must be reachable from the six conclusions `baseline`, `construction`, `Nearby.lower`, `exampleLower`, `exampleUpper` and `exampleCharge`. A name mentioned only in a statement cannot satisfy a proof path.

These checks rely on the Lean kernel, pinned toolchain and libraries and the integrity of the build and audit environment. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The estimates in asymptotic notation follow from the displayed finite inequalities. Historical comparisons, credit and the identification of the question in the literature require separate reading.

# Pair Coverings with Fourteen Blocks and the First Order Requiring Fifteen

[Paper 018](https://troytsv.github.io/project-lemma/papers/018/) · [Challenge](Mills018Comparator/Challenge.lean) · [Solution](Mills018Comparator/Solution.lean) · [Sources and credit](formalization.yaml)

Each pair of distinct points must occur together in some block. The blocks are indexed and can coincide. Write $T(k)$ for the integer part of $23k/7$, decreased by one if the remainder of $k$ modulo 21 is one of $1,2,6,7,11,14,15,18,19$.

## Three unconditional statements

* [Maximum order](Mills018/Completion/Physical27.lean) — For $k\ge7$, at most fourteen blocks of size at most $k$ can cover exactly $T(k)$ points and cannot cover more.
* [Transition](Mills018/Completion/Transition.lean) — For $k\ge13$ and $13k/4<v\le10k/3$, the minimum number of blocks of size exactly $k$ is fourteen if $v\le T(k)$ and fifteen otherwise.
* [First order](Mills018/Completion/Transition.lean) — For $k\ge13$, among all $v\ge k$ the first order with minimum exactly fifteen is $T(k)+1$. This order lies in the transition interval.

The paper also uses two published covering numbers to identify six as the least starting capacity. That inference is outside these three statements.

## Proof

Record each point by the indices of its blocks. Two such patterns intersect whenever the corresponding points share a block. At density $27v\ge88k$ with at least two points, [the support argument](Mills018/Completion/Physical27.lean) forces all fourteen of Colin Barker’s patterns after relabelling. A [modular inequality](Mills018/Price.lean) bounds the order by $T(k)$. Matching [constructions](Mills018/Seeds.lean) use a period of 21 and [small starting cases](Mills018/Threshold/SmallSeeds.lean).

For the transition, a point lies in at least four blocks, forcing at least fourteen blocks in the stated interval. [Fifteen-block constructions](Mills018/Completion/Band27.lean) use Arhan Canli’s incidence patterns. Separate covers handle capacities 16 and 25. Restricting to fewer points and enlarging blocks to size $k$ proves the statement about the first order.

## Replay and attribution

Run `lake build` here with Lean 4.36.0 and the pinned Mathlib dependencies. The Challenge imports two Mathlib modules and leaves three exercises. The Solution imports the proof directly. Its theorem types expand the block conditions and the whole residue formula.

This snapshot adapts the [v5.0.3 proof sources](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/018-fourteen-block-deficits/formal). It retains 42 modules unchanged and ports twelve to the Lean module system. The final module imports the fifteen-block construction directly and exposes the covering predicate used in the first-order theorem. The [earlier equality proof](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0) is included in the dependencies.

Troy Valiyaparampil directed the work. OpenAI Codex developed the proofs, checked the constructions, drafted the paper and prepared this package. [Prior work](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/018-fourteen-block-deficits/solution/PRIORITY.md) includes earlier individual designs and bounds. The code uses the [MIT license](../../../LICENSE). The separate paper and the [La Jolla Coverings Repository v1.2.1](https://doi.org/10.5281/zenodo.24119701) use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We encode the archived designs as incidence patterns and multiplicities. The contributors are listed in the [metadata](formalization.yaml).

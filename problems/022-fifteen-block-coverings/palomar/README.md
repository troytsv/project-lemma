# Pair Coverings with Fifteen Blocks and the Equality Case on Fifteen Labels

[Paper 022](https://troytsv.github.io/project-lemma/papers/022/) · [Challenge](Stars022Comparator/Challenge.lean) · [Solution](Stars022Comparator/Solution.lean) · [Sources and credit](formalization.yaml)

Every pair of distinct points must occur together in at least one block. The Lean statements use fifteen indexed blocks, each of size at most $k$. Allowing empty and repeated blocks makes this equivalent to using at most fifteen blocks.

## Integer bounds

The first three statements cover Theorem 1. For positive capacity $k$ and $v\ge2$, every covering satisfies $8v\le27k$. If $8v=27k$, a covering exists exactly when $24$ divides $k$. For $v=0,1$ the inequality is strict. When $k=24q$ with $q>0$, the attainable order is $81q$.

For $k\ge27$, put $a=\lfloor5k/24\rfloor$. The greatest possible number of points is

$$\max\{3k+\lfloor9a/5\rfloor,\;4k-3(a+1)\}.$$

At capacity 27 both terms give 90. The proof distinguishes the 24 starting capacities from 27 through 50. Adding 24 to the capacity increases the maximum by 81. The comparison makes no claim about the least starting capacity.

## Fractional maximum

The fourth statement proves the value in Theorem 2. For a pairwise intersecting family of nonempty subsets of fifteen labels, give each subset a nonnegative real weight. The load of a label is the sum of the weights on subsets containing it. At loads at most one the greatest total weight is $27/8$. The intersection test includes each subset paired with itself, excluding the empty subset. The family can have more than fifteen members.

Jan de Heer and Steve Muir’s 2011 covering of 81 points by fifteen blocks of size 24 already attained this ratio. The proof regroups their points by block membership and [checks the constructions](Stars022/Inverse15.lean). For the integer bound, [the incidence argument](Stars022/OriginalTriple47.lean) counts points with exactly four block memberships. The [final step](Stars022/Sharp15.lean) combines the geometric and arithmetic bounds.

The four comparison statements exclude the full coordinate classification of equality, the separate support theorem, the transition to sixteen blocks and the colouring applications. The paper includes those results.

## Replay and attribution

Run `lake build` here with Lean 4.36.0 and the pinned Mathlib dependencies. The Challenge imports only Mathlib and leaves four exercises. The Solution imports the checked proof directly. Thirteen public modules contain the proofs from 82 [released source files](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/022-fifteen-block-coverings/formal). A comment names each original file at the beginning of its section. The port combines imports and drops diagnostic axiom printouts.

The support reduction adapts the [fourteen-block argument](https://github.com/troytsv/project-lemma/tree/4a8fc64e5a10a3cab368c5544b9fed0290aaa6f5/problems/018-fourteen-block-deficits/formal/Mills018/Completion/Tight27.lean). The separate interval application uses the fourteen-block maximum. The four statements here need no external Project Lemma modules.

Troy Valiyaparampil directed the project. OpenAI Codex developed the proofs, reviewed prior work, constructed examples, formalized the results, drafted the paper and prepared this package. The [prior-work note](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/022-fifteen-block-coverings/solution/PRIORITY.md) explains the scope of the comparison.

The code uses the [MIT license](../../../LICENSE). The separate paper and Daniel M. Gordon’s [La Jolla Coverings Repository v1.2.1](https://doi.org/10.5281/zenodo.24119701) use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We express the archived 2011 design as twenty-one incidence lists with multiplicities.

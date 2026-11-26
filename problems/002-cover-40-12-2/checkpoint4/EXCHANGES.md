# Equal-incidence exchanges and a forest on the blocks

**Final consequence.** Once the two-pattern case is excluded, the population bound has a short independent derivation. The [distinct-subset-sum proof](DISSOCIATION.md) makes the matching graph a forest in every cover. For n>20 the heavy-block forest bound below gives x+y≤4. Also x≤d≤1, hence 2x+y≤5. The [centered Gram bound](../checkpoint2/low-count/POPULATION.md) requires

    961n²−20370n ≤ 6300(2x+y)+18900d.

At n=24 the left side is 64,656, increasing thereafter, while the right side is at most 50,400. At n=23 and d=0 the left side is 39,859 and the right side is at most 25,200. Thus n≤23 and n=23 forces d=1. The final arithmetic implications are both [Lean-checked](ForestSlots.lean). The finer table below records how this restriction emerged and provides a second integer check.

Fix the number n of rank-four points in a hypothetical fifteen-block cover with full blocks. Among covers with that n choose one maximizing the number d of doubled rank-four types. Equivalently one may fix all higher-rank rows first and maximize within the nonempty collection of admissible replacements of the low rows. This choice is an existence reduction. Its extra restrictions do not automatically hold for every original witness.

Two disjoint subfamilies of singleton four-types with the same sum of incidence vectors allow an exchange. Their sizes agree since each row sums to four. Reassign every point in one subfamily to a different type of the other, one per type. Every block retains its size. All memberships now come from the original pairwise-intersecting support, so every pair of physical points is covered, even when the two types now coincide. The destination singleton types become doubled, increasing d. Thus the chosen cover has no nontrivial such equality. Equal-sum removal of support is a standard integer-cone argument. The additional condition here is preservation of pair coverage and the low-point population. [Eisenbrand and Shmonin, Carathéodory bounds for integer cones](https://doi.org/10.1016/j.orl.2005.09.008)

Recall the earlier matching theorem on **point types**. A distinct type has at most one other rank-four type meeting it in three blocks. Make a different graph F on **block coordinates**: for each matched pair of types S∪{a} and S∪{b}, insert one edge ab. Multiple edges are initially allowed. Let x count the doubled–singleton matches and y the singleton–singleton matches.

The doubled side of a doubled–singleton match has a unique coordinate occupied by exactly its two physical low points. An edge from a different match cannot have that coordinate as endpoint. Thus these x edges are leaves on at least one side, and every cycle would consist solely of singleton–singleton matches. Orient such a cycle consistently, allowing a parallel pair as a two-edge cycle. At each edge the type difference is the destination unit vector minus the source unit vector. These differences sum to zero. The underlying type pairs are disjoint by the matching theorem, so the exchange just proved increases d. Hence F is a forest.

Let t be the count of coordinates containing at most two low points and f the count containing three or four. Each edge of F joins coordinates with at most four low points. A nonempty forest with x+y edges therefore gives t+f≥x+y+1. The earlier constraints t≥x+ceil(x/2), 2t+4f≥3x+2y, and the block-degree and Gram bounds still apply. [Earlier incidence arguments](../checkpoint2/low-count/POPULATION.md)

## Charging repeated high-point pairs

Every edge of F is a pair of blocks with at least ten common high points for a doubled–singleton match, or at least eight for a singleton–singleton match. For any high points u,v, the block coordinates they share induce a forest. If there are s shared coordinates, there are at most s−1 induced edges, and s≥1 by pair coverage. Thus the contributions of all edge intersections count each high–high pair at most its true intersection excess.

Write E for ordered low–low excess. Ordered high–high excess equals 420−10n+E. To see this, unordered excess over all point pairs is 15·66−780=210. Each low point has five units, so low–high excess is 5n−E. Subtracting low–low and low–high excess from 210 gives the stated ordered formula. Since E≤5n, summing the edge charges gives

    90x+56y ≤ 420−5n.

For a particular high point of rank r let a count its incident doubled–singleton edge intersections, meaning edges with both endpoint blocks containing that point. Define b analogously for singleton–singleton matches. At least nine or seven other high partners are present per edge respectively. Applying the same forest charge per partner gives 9a+7b≤11r−39. Also a+b≤r−1, a≤x and b≤y. Across all 40−n high points the sums of a and b are at least 10x and 8y. Their ranks equal five plus a total of n−20 extra units. The [integer calculation](forest.py) enumerates these constraints and the previous Gram inequalities, relaxing all requirements on which specific points belong to which edges. For a sum above the required edge incidences one can discard counted incidences to reach the threshold.

| n | Possible d in a cover chosen to maximize duplication, before new pattern exclusions |
|---:|---|
| 20–22 | 0–4 |
| 23 | 1–4 |
| 24 | 2–4 |
| 25 | 4 |
| 26 | none |

For the tight case n=25,d=3, the block degrees, Gram bound and aggregate forest charge leave (x,y)=(2,2). The two intersections of the heavier edges contain at least twenty high incidences on fifteen high points. At least five points lie in both, consuming at least eighteen excess units each. Each must have rank at least six. Only five units of rank above five are available. Exactly five points therefore have rank six and belong to both heavy edges; the other ten have rank five and belong to exactly one. A rank-six point has room for at most one further light edge after its eighteen units; a rank-five point also has room for at most one after its nine. This gives at most fifteen incidences in the two light edge intersections, which require sixteen. The contradiction illustrates the individual-vertex step in the checker.

No assumption on the actual coordinates or isomorphism types of the low rows enters these inequalities. The elementary fact that a forest induces at most s−1 edges on s vertices is also the reason repeated partner incidences are never charged twice beyond their available excess.

## A bound that holds without maximizing duplication

Join **any** two of the fifteen block coordinates if their blocks share at least eight points. All the points in such an intersection have rank at least five. Take any forest in this graph. For a rank-r high point let z be the number of its forest edges whose two blocks contain that point. On each such edge there are at least seven other common points. The induced-forest argument for each partner gives 7z ≤ 11r−39. Since r≥5, integer arithmetic yields z≤2r−8, strictly when r>5. The high ranks sum to 180−4n on 40−n points, so their z values sum to at most forty. If n>20, some high point has rank above five, and the sum is strictly less than forty. Every forest edge requires at least eight incidences in this sum. Hence every forest of heavily intersecting blocks has at most **five edges if n=20, and four edges if n>20**. This applies to every cover, including those with no doubled types, irrespective of cycles in the original graph.

The arithmetic deduction from the per-point charge through the final edge bound was checked with Lean 4.36.0, mathlib 4.36.0, with warnings treated as errors. Its printed axioms were propext, Classical.choice and Quot.sound. The reduction from block intersections to the charge is the ordinary proof above. [Lean source](ForestSlots.lean)

For prior work, the finite forest charging step is the counting analogue of Hunter's spanning-tree inequality for a union of events. The equal-incidence exchange is an instance of integer-cone support reduction. We found no source applying their combination to this covering parameter or proving these numerical restrictions. Priority for the specialization remains open. [Hunter, An upper bound for the probability of a union](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/an-upper-bound-for-the-probability-of-a-union/092D711504BA968EF0D1D903A2685D60)

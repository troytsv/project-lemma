# Why can’t one label lie on four of the nine selected sets?

[Problem 022, version 1.0.4, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.4/fifteen-block-coverings-v1.0.4.pdf#page=5) studies intersecting sets of block labels called **types**. Among the types, Lemma 4 supplies nine four-element sets, any two sharing exactly one label. Call them **rows**. We now use the original positive weights of all types. Their total is $W\ge78$, and the load at each of the fifteen labels is at most $C=93/4$.

A label is **active** if it appears in a row. Its degree counts those rows. A degree of five would require $1+5\cdot3=16$ labels, since rows through one label share nothing else. Two labels can therefore meet at most eight rows. Every type meets all nine, so each needs at least three active labels.

## At most one triple can meet all nine rows

Suppose $x$ has degree four. The four rows through $x$ use thirteen labels. Each remaining row must meet those four separately, using all four of its places. So exactly thirteen labels are active.

A triple meeting all rows must contain $x$. Without $x$ it would need four labels just to hit the four disjoint remainders. The same applies to **every** degree-four label.

Each of the other two labels in the triple lies in one row through $x$. To hit the five remaining rows their degrees must therefore sum to at least $5+2=7$. At least one, say $y$, has degree four. If a third degree-four label exists, all three choices are forced.

Otherwise the last label $z$ has degree three. The five rows missing $x$ are hit exactly once each, since $y$ and $z$ have only $(4-1)+(3-1)=5$ incidences there. The four rows through $y$ also cover all thirteen active labels, so one contains $z$. It must contain $x$ too, or a row missing $x$ would be hit twice.

Thus $z$ lies in the unique row containing both $x$ and $y$. Each row has degree sum $4+8=12$, counting itself four times and every other row once. The two labels beside $x,y$ have degrees summing to four. Both are active, so at most one has degree three. This proves uniqueness whenever a triple exists.

## Why the loads force a contradiction

Let $T$ be the weight of types with exactly three active labels. All other types use at least four. Summing the thirteen active loads gives

$$
4W-T\le13C,\qquad T\ge312-13\cdot93/4=39/4.
$$

In particular such a triple exists. All types counted in $T$ share it. Sum the loads on any one of these types. Every type contributes at least once, and those in $T$ contribute at least twice more. The sum is at least $78+2\cdot39/4=97.5>4C=93$. The chosen type needs both inactive labels.

That leaves just one possible type for the entire weight $T$. It contributes five times to its own load sum, so that sum is at least $78+4\cdot39/4=117$. The five labels can carry only $5C=116.25$.

This rules out degree four. Finding the nine rows and excluding further four-element types are separate parts of the proof.

*Prepared by OpenAI Codex. No human review of this note.*

Earlier editions · [Problem 022, version 1.0.3, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.3/fifteen-block-coverings-v1.0.3.pdf#page=5) · [Problem 022, version 1.0.2, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.2/fifteen-block-coverings-v1.0.2.pdf#page=5) · [Problem 022, version 1.0.1, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.1/fifteen-block-coverings-v1.0.1.pdf#page=5) · [Problem 022, version 1.0.0, pp. 4–5](https://github.com/troytsv/project-lemma/releases/download/fifteen-block-coverings-v1.0.0/fifteen-block-coverings-v1.0.0.pdf#page=5)

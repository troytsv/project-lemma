# 050 · Can 2,212 blocks cover every six-set?

[Covering six-sets by nine-sets on 25 points](paper/paper.tex) · 1 January 2027 · v1.0.0

A block is a choice of nine of the 25 points. It covers all $\binom{9}{6}=84$ six-sets inside it. There are $\binom{25}{6}=177{,}100$ six-sets to cover. With 2,212 blocks we would have 185,808 places, leaving 8,708 for repeated coverage. Why is that too little?

**Every cover needs at least 2,213 blocks**, even if different entries in the list can be identical. Counting places alone gives 2,109. [Horsley and Singh, Theorem 18(a)](https://arxiv.org/pdf/1706.06825v2#page=12) gives 2,112, so the gain over that bound is 101. The paper leaves open whether 2,213 can be attained.

## Look through five points

Fix a five-set $U$. Each of the 20 other points must occur with $U$ at least once. Remove $U$ from every block containing it. The remaining four-sets form its **link**. Five members would have to partition the 20 points. Six members have four extra places. These counts are tied together because each repeated six-set contributes to all six links obtained by dropping one point.

All four extra places can go to the same point. Take five disjoint triples, add a common point to each, and use the other four points as the sixth member. The repeated point occurs five times, every other point once. The sum of squared excesses is $4^2=16$. There are no pairs of members sharing two or three points. In the paper's scaled local inequality this link contributes $217056+2456432-178571\cdot16=-183648$. The proof has to show that other links can pay for deficits like this one.

## Five requests at one link

To see why payments have to be shared, use a deliberately large cover on the labels 1 through 25. Write `12345` for the set of those five labels. Let $D$ be `12345678` and $U$ be `12345`. Start with the two blocks formed by adding 9 or 10 to $D$.

For each six-set $H$ below, add five blocks by adjoining to $H$ the successive triples that partition 11 through 25. Protect all five-subsets of $H$ except the indicated one. Finish by adding every nine-set containing no protected face.

| Center $H$ | Face left unprotected | Pair $P$ removed | Choices of label | Two receiving faces |
| --- | --- | --- | --- | --- |
| `234567` | `34567` | `67` | 1 or 8 | `12345` or `23458` |
| `134567` | `34567` | `67` | 2 or 8 | `12345` or `13458` |
| `124568` | `12568` | `68` | 3 or 7 | `12345` or `12457` |
| `123568` | `12568` | `68` | 4 or 7 | `12345` or `12357` |
| `123478` | `23478` | `78` | 5 or 6 | `12345` or `12346` |

Each protected face belongs to just one center. Its seven blocks supply every possible sixth point. Any six-set containing no protected face extends by three new points outside $D$. Both receivers in every row admit all four-point additions outside $D$, so each is an ordinary face in the terminology of the paper.

Try the first row. Of the seven blocks through `234567`, two contain both 1 and 8. Each of the other 17 points outside the center occurs once. This makes the center **paired**. A label is **hot** if deleting it leaves a face occurring in just those seven blocks. The five protected faces give five hot labels.

Such a center requests one unit for each hot pair. The table shows the pair that can send a request to $U$ in each row. In the first row remove `67` to leave `2345`. Adding 1 or 8 gives the two receivers. The opposite center `123458` occurs in just the two starting blocks, so the rule sends half a unit to each receiver.

At $U$, adjoining any of 6, 7 and 8 picks out those same two blocks. For instance, `123456` contains the protected face `23456`, and only the two starting blocks through that face contain 1. A request marks the whole class of labels with this incidence. Each occurs once more than required, so these are **1-marks**. Each of the five labels of $U$ can be the omitted label for at most one request to this class. All five are used here.

1. **Split between faces.** Always adding the smaller label would send five units of 234,600 to $U$, exceeding even three general allowances of 234,600 by 469,200. Splitting sends 586,500 to $U$.
2. **Share across the class.** Splitting each incoming half-unit just between its two named labels gives 234,600, 175,950 and 175,950, since 6, 7 and 8 occur four, three and three times. Label 6 exceeds its allowance of 195,500 by 39,100. An equal share across the class gives exactly **195,500 per label**.

The [example check](verification/README.md#check-the-five-requests) reconstructs the five requests in Table 4 of Section 5.1 without listing all 2,042,975 possible blocks. This example tests the local transfers only.

## How the contradiction works

Suppose a list of at most 2,212 entries works. Keep one copy of each block and add unused blocks to reach exactly 2,212 distinct ones. The global identity (G) in Section 3 now gives a strictly negative total. Its terms are the link contributions, three squared norms and a remainder that is nonnegative by coverage.

The local inequality (L), stated in Section 2 and proved in Section 5, adds corrections for five-sets and eight-sets in many blocks. The transfers above help show that the corrected link contributions sum to at least zero. Section 4 shows that the three squares together cover the corrections. This forces the total in (G) to be nonnegative, a contradiction.

## How many pairs can share a triple?

The local estimate also needs a bound on ordered pairs of distinct link members meeting in three points. Among 15 distinct four-sets, suppose the largest number containing a common triple is 11. Those 11 give $11\cdot10$ ordered pairs. Each remaining four-set can meet at most two of the 11 in three points. To do so it must contain two points of the triple, leaving room for only two of the 11 distinct fourth points. Counting both orders gives at most $4\cdot4$ more pairs. The last four contribute at most $4\cdot3$ among themselves, for a bound of **138**.

For the remaining links, Section 5.4 uses piecewise linear estimates. Lean uses a table that combines this removal argument with a count of two-step walks from Section 5.3. The [walk check](verification/README.md#check-the-walk-bounds) shows why even two identical copies of the table can fail the arithmetic test.

## Read the formal argument

[Statement.lean](Statement.lean) requires every witness to coverage to be an active index. In [FinalCover.lean](formal/FinalCover.lean#L12439), `Paper050.indexed_cover` specializes `Assembly2213.covering_2213` to the types in that statement. Earlier in the same file, `GlobalCounting.normalize` handles repetitions, `GlobalCounting.double_balance` gives the scaled identity, `Route.tickets_upper` bounds the requests and `Assembly2213.Final.all_local_paid` proves (L).

Three shorter modules supply the underlying arguments. [CoverFaces.lean](formal/CoverFaces.lean) counts common subsets, [JohnsonSquares.lean](formal/JohnsonSquares.lean) proves nonnegativity by sums of squares, and [FaceKernels.lean](formal/FaceKernels.lean) applies those forms to indexed sets.

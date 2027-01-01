# Covering six-sets by nine-sets on 25 points

**050 · [Article](https://troytsv.github.io/project-lemma/papers/050/) · [Paper (PDF)](paper/paper.pdf) · [Lean proof](formal/FinalCover.lean#L12439) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

From 25 people, how many groups of nine must we choose so that every group of six appears together at least once?

**At least 2,213 blocks are needed.** Each group of nine is a block. The list may repeat a block, and each occurrence counts. [Theorem 1](paper/paper.pdf#page=1) raises the [published lower bound of 2,112](PRIORITY.md) by 101. It leaves open whether 2,213 blocks suffice.

## Why counting falls short

There are 177,100 six-sets and each block contains 84 of them. Dividing and rounding up gives a lower bound of 2,109. With 2,212 blocks we would have $2{,}212\cdot84-177{,}100=8{,}708$ places for repeated coverage. What prevents us from fitting all the repetitions into those places?

Fix five people. The blocks containing them must supply the other 20 people in groups of four. These groups form a **link**. Five groups would have to partition the 20 people. Six groups have four extra places. Give them all to one person, who then appears in five of the six groups of four. Each of the other 19 appears once. This link contributes a negative amount to the sum in the proof.

## Why share a charge?

The proof charges each deficit to other links. The [worked example](GUIDE.md#five-requests-at-one-link) uses a larger cover to show how this works. Five requests for one unit each can all go to the link of people 1 through 5. Splitting each request between its two possible links leaves $5/2$ units here. People 6, 7 and 8 can each take $5/6$ of a unit, just enough in total.

Two requests name the pair $(6,7)$, two name $(6,8)$ and one names $(7,8)$. Dividing each incoming half-unit between the two people named gives loads of $1$, $3/4$ and $3/4$. That puts person 6 over the limit. But all three appear in exactly the same two blocks through the fixed five, so they can share the charge equally. Each then pays exactly $5/6$ of a unit, or 195,500 on the paper's scale of 234,600 per unit.

The local argument proves that the corrected contributions sum to at least zero. At 2,212 blocks a global identity and three sums of squares force the same sum below zero. The [proof guide](GUIDE.md#how-the-contradiction-works) connects the two estimates to the [formal statement](Statement.lean).

[Earlier work](PRIORITY.md) · [Replay the proof](formal/README.md) · [Check the examples](verification/README.md) · [Contributions](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

Preprint `cover-25-9-6-v1.0.0` · 1 January 2027

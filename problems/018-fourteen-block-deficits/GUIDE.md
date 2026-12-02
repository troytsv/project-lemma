# Why fourteen machines sometimes lose one record

Suppose fourteen machines each have room for 113 records. A record may be copied to several machines. Every pair of distinct records must appear together somewhere. How many different records can the machines hold?

A fractional calculation gives a ceiling. Multiply the capacity by 23, divide by 7 and round down. At capacity 113 the ceiling is 371. The construction in this paper fits all 371. At capacity 115 the ceiling is 377. It, too, can be filled. But at 116, the ceiling rises to 381 and the best possible arrangement holds **380**. Redistributing the records over the machines cannot fit the missing one.

To apply the rule, take the remainder after dividing the capacity by 21. If it is 1, 2, 6, 7, 11, 14, 15, 18 or 19, subtract one from the rounded-down ceiling. At every capacity of 112 or higher this gives the exact answer. The predicted number can already be achieved at every capacity starting at six. In the small unresolved cases, the question is whether a *different* arrangement can squeeze in one more.

## Why the answer repeats

Colin Barker recorded an arrangement of 69 records on fourteen machines of capacity 21. Make a second copy of its records with fresh names and use exactly the same placement. Two records following different placement lists already share a machine. Two following the same nonempty list share one too. You can keep adding 69 records for each extra 21 slots per machine. Combined with a handful of starter arrangements this produces a construction in every remainder class.

Proving that nobody can do better takes a different idea. The earlier fourteen-machine papers determined the best fractional ratio and classified the placements that attain it. Here the key is recognizing Barker's pattern even in an arrangement that falls slightly short. Consider a record's placement list as a set of machine names. At high density the proof can focus on a subfamily of at most fourteen lists with positive weights. In one case, eleven lists have length four. Those lists contain exactly 44 machine names counted with repetition. A proposed alternative shape would need at least 45 occurrences just to carry its load. Other shapes force too many disjoint pairs into a five-element set. These counts eventually force a copy of Barker's placement lists. Once they occur, counting extra overlaps on nine specific lists modulo three explains precisely when the final record cannot fit.

## What still has to be decided

Version 2 guaranteed the formula from 364 onward and left 48 possible tests for its first permanent success. Version 3 lowers those figures to 112 and fourteen. At capacity 15, for example, the question is whether fourteen machines can accommodate 49 records while meeting the pair rule. Checking an example means checking every pair. Proving that no arrangement works requires an argument covering all possible placements. If any of the fourteen tests succeeds, the last successful one tells us the exact threshold. If none succeeds, a classical result at capacity six makes six the threshold.

This is a pure mathematical limit on sharing and duplication. The storage story explains the constraint. An actual storage system also has to handle failures, traffic and updates, which this model does not address. The immediate use is for researchers studying covering designs: the proof determines an infinite family exactly and specifies fourteen finite questions through which it can be sharpened further.

[Fractional optimum, Problem 001](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) · [Barker extremizers, Problem 017](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0) · [Current manuscript](paper/paper.pdf) · [List of all fourteen tests](formal/Mills018/Threshold/Sharper.lean)

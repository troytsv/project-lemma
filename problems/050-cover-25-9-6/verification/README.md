# Two checks for the covering proof

From the directory containing [the guide](../GUIDE.md), use Python 3.8 or later. Both checks use only the standard library. On Windows replace `python3` with `py -3` in either command.

## Check the five requests

[example.py](example.py) reconstructs the cover from Table 4 and its accompanying text. It checks the five requests to the face $U=\{1,2,3,4,5\}$ and the two stages of sharing the charges.

~~~sh
python3 -I -B -X utf8 verification/example.py
~~~

The expected output is

~~~text
1964717 blocks cover 177100 six-sets. 451 require special blocks.
Hot pairs for omitted labels 1 to 5 = 67 67 68 68 78
Smaller label only, excess over general and refined totals = 469200 586500
Half to each face, then by pair = 234600 175950 175950
Largest excess over the refined allowance = 39100
Half to each face, then by class = 195500 195500 195500
~~~

### Count the blocks by intersections

A block's **trace** is its intersection with the first eight labels $D$. A trace $A$ containing no protected face contributes $\binom{17}{9-|A|}$ blocks. There are just 256 traces to inspect. The 27 special blocks all contain protected faces and are counted separately.

A six-set with a protected face either uses one of 25 protected five-sets and one of 17 exterior points, or lies entirely in $D$. In the second case 26 of the 28 six-sets contain a protected face. Only `345678` and `125678` avoid them. The checker requires all $25\cdot17+26=451$ six-sets to occur among the special blocks. All others extend by adding three exterior points without changing their trace.

### Trace the charges

The checker starts from the centers and their skipped faces. It recovers the degrees, hot pairs, two receivers in each row and the common incidence of 6, 7 and 8 at $U$. Each receiver has degree above eight, so it is ordinary and the degree-eight discount cannot apply.

* Sending every request to the smaller label puts $5\cdot234600$ at $U$. This exceeds $3\cdot234600$ by 469,200 and $3\cdot195500$ by 586,500.
* Splitting between faces gives the right total. Dividing each half only between the named pair still puts $4\cdot58650=234600$ on label 6. Its allowance is 195,500. Sharing across all three labels instead uses each allowance exactly.

Lean multiplies both sides of the comparison by five. [`Route.price`](../formal/FinalCover.lean#L10016) stores a half-request of 117,300 as 586,500. At this receiver [`Route.tickets_upper`](../formal/FinalCover.lean#L10328) compares five such entries with $5\cdot3\cdot195500$.

## Check the walk bounds

Run [walk.py](walk.py) on the unmodified [FinalCover.lean](../formal/FinalCover.lean). It checks the file's SHA-256 before reading either table. A change of line endings also changes the digest.

~~~sh
python3 -I -B -X utf8 verification/walk.py formal/FinalCover.lean
~~~

The expected output is

~~~text
PASS 77deead1f42a56f20313f966139b708df65f0b38e5396adccca414cc3d97cfc0
Walks and LocalCost agree. Each passed 1206 cells, 1139 steps, controls 138 576 584
Matching 139 copies both rejected for odd (15,11)
~~~

[Walks](../formal/FinalCover.lean#L3333) uses the table to bound ordered pairs of distinct four-sets meeting in three points. [LocalCost](../formal/FinalCover.lean#L7109) uses a second copy to calculate the charges. Each copy packs 12 bits per entry into one integer. Row $d$ counts members (0 to 66), and column $t$ caps the number containing any one triple (0 to 17). Entry $(d,t)$ starts at bit $12(18d+t)$, counting from bit zero at the low end.

The checker rebuilds all $67\cdot18=1206$ entries using the removal and walk bounds in Section 5.3. It uses integer square roots and carries forward the preceding column's bound to allow for smaller maxima. It compares each copy with this calculation. For the $67\cdot17=1139$ entries with $t>0$, it also checks the conditions in [`Walks.step`](../formal/FinalCover.lean#L3346). Each bound must be even and at least as large as the preceding column. When the maximum can equal $t$, either removal suffices or the walk inequality rules out the next even count and all larger counts.

[`Walks.control`](../formal/FinalCover.lean#L3341) gives the three spot checks. The [guide](../GUIDE.md#how-many-pairs-can-share-a-triple) works out the removal estimate for `R 15 11 = 138`. The derived bound `star` gives 576 at 33 members and 584 at 34, on opposite sides of its change of formula.

**Why is agreement insufficient?** The checker flips the low bit of entry $(15,11)$ in both integers in memory. The copies still agree, but both now say 139. Each fails the parity check because reversing an ordered pair gives a second, distinct pair. The source file stays unchanged.

These calculations check the table arithmetic. The [formal proof](../formal/README.md) justifies applying the bounds to links and proves the lower bound for every indexed cover.

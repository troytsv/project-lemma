# Checking the constructions and the boundary cases

From the problem directory, run these commands with Python 3.11 or later. No extra libraries are required.

~~~sh
python3 -I -B verification/physical.py
python3 -I -B verification/residues.py
~~~

[The first script](physical.py) reads the [actual construction data](../formal/C16Data.lean). An entry records a single person. Bit $i$ assigns that person to block $i$, with the first bit numbered 0. For instance, `0x0249` assigns a person to blocks 0, 3, 6 and 9. Two equal entries are still two people. [The checker](people.py) builds the sixteen sets, checks sizes and labels, and starts with all unordered pairs. Every block removes the pairs it covers. A valid construction leaves no pair.

The [expected checks](people.json) cover each seed for $3\le k\le29$ with zero, one and two copies of the 93-person extension, plus the exceptional construction at $k=13$. They include shifted labels, removal of an incidence, enlargement and deduplication of blocks, and the reverse conversion to indexed slots. Removing a person by mistakenly merging equal masks must fail on the original set of people.

For a concrete comparison, the ordinary seed at $k=13$ serves 43 people. Adding the packet gives 136 people at capacity 40. The separate 44-person construction also fits at 13. Appending the same packet to that construction keeps every block within capacity 40 but leaves 687 uncovered pairs, including people 0 and 93. This refutes that particular extension. The [Lean theorem](../formal/C16Sharp.lean) rules out **all** 137-person covers at 40.

[The second script](residues.py) recomputes the [27 arithmetic rows](residues.json). Each row gives the seed capacity, its first forbidden ordinary population, the quotient and remainder of $4k-v$ by 3, the three differences $7v-24k$, $5v-15k-12\lfloor(4k-v)/3\rfloor$ and $4v-13k-4\lfloor(4k-v)/3\rfloor$, and the last integer step at which the first difference is nonpositive. A negative last step means there is no such nonnegative step. The exception replaces the first forbidden size 44 by 45 at $k=13$ only.

Along each ordinary progression, adding $(27,93)$ increases $4k-v$ by 15. The three differences change by $3,0,1$, respectively. The script checks the six pairs below the cutoff and the three on it. The formal proof uses [a separate reduction](../formal/C16Sizes.lean) to capacities below 50 at or below the cutoff. See the [proof guide](../formal/README.md) for the upper bounds and complete replay.

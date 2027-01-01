# Checking the fixed selections on actual words

[The example script](examples.py) uses the bit at index $i$ for coordinate $i$, starting at zero. A hit at $s$ means that all the checks vanish on the **same** word $i\mapsto x_{i+s}$. These finite checks supplement [the general proof](../formal/README.md).

At lengths 3, 6, 9 and 12 the script examines every binary word. Each word has a hit, and for every position some word has just that hit. For instance, at length 9 the support $\{6,7,8\}$ gives only index 2.

Two failures separate the hypotheses for the three-check kernel. With jump 2 at length 12, the row count is even but the jump has order 6. The word supported on $\{3,7,11\}$ has no hit. At length 18 the same jump has odd order 9 but there are three rows. The word supported on $\{3,9,15\}$ has no hit. At length 36, jump 8 has order 9 and there are six rows. The word supported on $\{9,15,21,27,33\}$ has just the hit at zero.

At length 24, interleaving two rows of length 12 gives hits 12 and 13 on the support $\{6,7\}$. Using one row of length 24 instead gives just index zero on $\{9,15,21\}$.

## Three ways to choose 36 positions at length 48

Interleave four rows of length 12, using jump 8 on each. For the word supported on $\{24,25,26,27\}$ the full set of hits is $\{36,37,38,39\}$. Each selection below contains twelve indices in each residue class modulo three.

| Selection | Complete classes modulo four | Hits of this word |
| --- | --- | --- |
| All indices except those congruent to 3 modulo four | 3 | 36, 37, 38 |
| Replace 36 in the first selection by 3 | 2 | 37, 38 |
| Indices 0 through 35 | 0 | None |

The length-12 check guarantees at least one hit per complete class on every word. The common witness therefore attains all three minima. Even 44 positions can fail if the four missing positions are exactly its hits.

The other space in the script uses one row of length 48 with jump 32. A word with a unique hit and its rotations force every position. Both spaces have codimension three and 48 distinct images. Complete classes explain the difference between minimum selection sizes 12 and 48.

The driver requires the four output lines of this script exactly. [The hosted reader](hosted_replay.py) compares a supplied Linux transcript, command and object records, and the audit evidence with the source files. Its input must come from a separately authenticated run. It cannot establish the origin of an archive.

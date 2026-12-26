# Independent checks on small games

From the problem directory run the following with Python 3.11 or later. [The script](verify.py) uses the standard library and reads no Lean objects, proof tables or saved answers.

```sh
python3 -B verification/verify.py
```

## Direct play

For a word of length $c$, the check tests membership using the bit at the requested index, treating negative integers as absent and all indices at least $c$ as present. After a legal opening $x$ it enumerates the positive survivors below $x+c$. Each later move removes its translates by the original semigroup. The minimum excluded nonnegative integer among the child values gives the value of the current position. Zero means a loss for the player to move.

| Word | Opening | Positive survivors | Value after opening |
| --- | --- | --- | --- |
| `0111001` | 4 | 5, 7, 10 | 3 |
| `0111001` | 5 | 4, 7, 8, 11 | 0 |
| `0111000` | 4 | 5, 6, 7 | 1 |
| `0111000` | 5 | 4, 6, 7, 8 | 2 |

Changing one bit in the first word restores 6 and changes both remainders. In particular, the comparison between 4 and 5 depends on which differences are present.

The graph checks solve Node Kayles, the lit-coin game and the game of surviving slots by separate move rules. They cover zero, one and two isolated vertices, and the two orientations of a single edge. A repeated edge exercises the allocation of distinct coin groups. In the one-vertex example, omitting the switch diagonal destroys the forced opening. The check also keeps the participant whose degree becomes zero.

## Checking the large integer labels

The two smallest graphs already give lengths with hundreds of digits in base two. The script answers individual membership queries. It compares **every labelled row against every target** by testing the actual difference in the semigroup. Ten further probes per example, one for each panel and width, check a missing summand. Restoring that summand would delete the selected target.

| Graph | Targets | Labels | Incidences tested | Value after $m$ | Bits in the integer $c$ |
| --- | --- | --- | --- | --- | --- |
| Empty | 11 | 15,902 | 174,922 | 1 | 787 |
| One vertex | 15 | 29,616 | 444,240 | 0 | 806 |

The controls use a second choice of names. For $N$ names take a prime $p>\max(N,24)$. In base $32p$, name $i$ has leading digit 1 and the next 24 digits are the residues of $i^r$ modulo $p$, for $1\le r\le24$ and $1\le i\le N$. Sums of at most 24 names have no carries. The leading digit counts terms and Newton's identities recover the multiset from the power sums, since the integers 1 through 24 are invertible modulo $p$. The script checks the size bound and ordering. The [formal proof](../formal/README.md) covers the canonical greedy names and the complete output word.

## How the value check works

For each surviving target set $T$, keep all original labelled rows and denote the resulting value by $G(T)$. Write $b(T)$ for the parity of the number of rows missing every target in $T$. Such rows are isolated moves. Removing them changes the value by bitwise exclusive-or with $b(T)$.

On the remaining support, deleting a target $j$ therefore gives $G(T\setminus\{j\})\mathbin{\mathrm{xor}}b(T)$. Playing a row that hits $H\subseteq T$ gives $G(T\setminus H)\mathbin{\mathrm{xor}}b(T)\mathbin{\mathrm{xor}}1$. The extra toggle removes the played row, which is counted as an isolated row in the child with all rows restored. Take the minimum excluded value of these options and toggle back by $b(T)$. This recurrence runs over subsets of the 11 or 15 targets.

The calculation uses the paper's description of the remainder after $m$. Its unlabelled positive points are isolated and their number $m-1-|T_{\mathrm{initial}}|-|E|$ is even in both examples. The script checks that parity. It neither materializes the dense word nor enumerates unrestricted openings. The all-opening conclusion, including the two graph examples, is proved in [Reduction.lean](../formal/Reduction.lean).

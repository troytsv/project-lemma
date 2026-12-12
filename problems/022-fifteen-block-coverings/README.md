# Pair Coverings with Fifteen Blocks and the Equality Case on Fifteen Labels

How many records can fifteen machines hold if every two records must appear together somewhere? Each machine can store at most $k$ records, and a record can be copied to several machines.

**At capacity 27, the answer is 90.** Adding one more record requires a sixteenth machine. The fractional estimate alone allows 91. The obstruction comes from how often a point can have the same four block memberships.

[Read the preprint](paper/paper.pdf) · [Worked example and proof guide](GUIDE.md) · [Exact statements](Statement.lean) · [Verification](formal/VERIFICATION.md) · [Earlier work](solution/PRIORITY.md)

## The maximum

Write $N_{15}(k)$ for the largest number of points whose pairs can be covered by at most fifteen blocks, each of size at most $k$. Empty and repeated blocks are allowed. For every positive integer $k$, the bound $8N_{15}(k)\le 27k$ is attained exactly when $24$ divides $k$.

For every integer $k\ge27$, let $a=\lfloor5k/24\rfloor$. Then

$$N_{15}(k)=\max\{3k+\lfloor9a/5\rfloor,\;4k-3(a+1)\}.$$

The formula is proved from 27 onward. The paper makes no claim about the earliest starting capacity.

## Equality and applications

For pairwise intersecting nonempty subsets of fifteen labels with nonnegative real weights and load at most one per label, the greatest total weight is $27/8$. After dropping zero weights, a single relabelling gives the nine grid types and a nonnegative four-by-three array. The [proof of Theorem 2](formal/Necessary22.lean) recovers the coordinates and the [converse](formal/Converse22.lean) works for every array with the stated margins. Jan de Heer and Steve Muir's 2011 covering already attained this ratio.

The paper also determines where the minimum number of blocks changes from fourteen to fifteen and sixteen within a stated interval. At capacity 344 the answers are fourteen for 1,119–1,130 points, fifteen for 1,131–1,160 and sixteen for 1,161–1,180. The last endpoint is the reach of the construction.

For fifteen stars with a common centre and at most $k$ edges each, the greatest possible minimum common palette size is $N_{15}(k)$ for $k\ge27$. The extension to arbitrary graphs is asymptotic and uses a cited theorem.

[Publication status](PUBLICATION.md) · [Citation](CITATION.cff)

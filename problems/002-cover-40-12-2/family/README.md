# Pair coverings at block-to-point ratio 3/10

For positive integers $n$, the verified conclusions are

| $n$ | $C(10n,3n,2)$ | Basis |
|---|---:|---|
| 1 | 17 | Point incidence count and affine-plane construction |
| 2 | 16 | Published exact value; independently follows by doubling any smaller cover to the excluded forty-point case |
| 3 | 15 | Published exact value, also derived and checked below |
| 4 | 16 | [Fifteen-block impossibility](../paper/paper.pdf) and doubled 20-point construction |
| $n\ge5$ | 15 | Problem 001 lower bound and common-support addition |

## Proof and certificates

The forty-point lower bound closes the previously undecided scale and independently reproves the scale-two lower bound. The methods and source comparison below identify which ingredients predate the investigation. [Final proof map](../solution/README.md) · [Closing historical review](../solution/PRIORITY.md)

Problem 001 proves that a covering with at most fourteen blocks satisfies $7v\le23k$. At $(v,k)=(10n,3n)$ the inequality would require $70n\le69n$, so the family has lower bound 15. The released manuscript gives the fractional load proof. [Project Lemma 001](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0)

For $n=1$, each point must belong to at least five triples to cover its nine partners. Counting memberships gives at least $\lceil50/3\rceil=17$ triples. The twelve affine lines on $\mathbb F_3^2$ cover the old pairs. Add one point and five triples that pair it with all nine old points, for a total of 17.

For $n=2$, Gordon, Kuperberg and Patashnik (1995), Table II, mark row $v=20$, column $k=6$ as $16^{v*}$. Their key identifies the construction as Todorov's and the asterisk as optimality. A point incidence count alone gives 14, so the lower bound is among the non-Schönheim pair-cover bounds for which the explanatory paragraph after Table III cites D. T. Todorov, *A table for the coverings of pairs*, Proc. 15th Conference of the Union of Bulgarian Mathematicians (1986), pp. 472–481. The original proceedings proof was unavailable in this audit. La Jolla independently lists the same exact value and cites the *Handbook of Combinatorial Designs* for its lower bound. This audit uses the published exact value for the lower bound. [Gordon–Kuperberg–Patashnik, arXiv Table 2](https://arxiv.org/html/math/9502238) · [La Jolla (20,6,2)](https://ljcr.dmgordon.org/cover/show_cover.php?v=20&k=6&t=2)

The 16 block rows in the checker are the La Jolla simulated annealing construction. Replace each point by two distinct copies and each block by the union of its point copies. Copies from different points share a block because the original points share one. Copies of a single point share any block through that point. This gives the 16-block upper bound for $n=4$ and matches the construction method listed by the successor repository. [Successor listing](https://www.coveringrepository.com/systems.aspx?k=12)

For the 15-block construction, use the twenty nonempty subsets of $\{1,\ldots,15\}$ in [common-support.json](common-support.json). A subset specifies the indices of all blocks through a point of that type. Any two distinct types intersect and equal types also intersect. With a nonnegative multiplicity $m_T$ for each type $T$, form $m_T$ distinct points and assign them to their indicated blocks. Every pair is covered. If the total multiplicity is $10n$ and the coordinate sums are at most $3n$, fill each block arbitrarily to size $3n$. Discard duplicate blocks if padding produces any. The 15-block lower bound implies that a valid result at this ratio has exactly 15 distinct blocks.

The three stored columns have total multiplicities 30, 50 and 70 and maximum coordinate loads at most 9, 15 and 21 respectively. The columns share the support of the 70-point cover by Arhan Canli (Quantavane), with the $n=3$ and $n=5$ multiplicities computed in the November 25 discovery campaign by reweighting those types. The 70-point source is credited and archived in Problem 001. [Quantavane certificate](https://quantavane.com/results/coverings/c-70-21-2/) · [Problem 001 source data](../../001-mills-number-14/certificates/README.md)

Adding two multiplicity vectors on this support adds their point counts and their coordinate loads. It preserves coverage across the two sets of points because all types intersect. Doubling the $n=3$ column gives $n=6$. Thus $n=5,6,7$ give one base for each residue modulo 3. Repeated addition of the $n=3$ column proves $C(10n,3n,2)\le15$ for every $n\ge5$.

## Literature and priority

The covering-hunt repository also supplies a fifteen-block witness on seventy points in a commit dated 17 October 2026. A separate check verified all 2,415 pairs. The multiplicities used here derive from Canli's published witness. [Seventy-point block list](https://github.com/Meliwat/covering-hunt/blob/b9ee6c3c07af209b73fcd5e4e155a088f468119a/records/C70_21_2_b15.txt) · [Dated source audit](../solution/NOVELTY-2026-11-30.md)

- Gordon–Kuperberg–Patashnik already tabulated $C(30,9,2)=15$ as $15^{v*}$ in 1995 and use multiplicative scaling in §6.1. In particular the upper bound for every multiple of $n=3$ follows from historical work. Problem 001 later records exact results for $n=5,6,7$ using archived or independently published upper bounds. [1995 paper](https://arxiv.org/html/math/9502238) · [Problem 001 comparisons](../../001-mills-number-14/results/README.md)
- In the bounded-clique formulation the forty-point question is whether $f(15,40)\le12$ in Horák and Sauer's notation, where $f(b,v)$ is the minimum largest clique order among $b$ cliques covering the edges of $K_v$. Their article studies small $b$ and the limit of $f(b,v)/v$. The ratio question also appears in Shiloach, Vishkin and Zaks's $N(k,v)$ notation. Their exact ratio-only regime covers $k/v\ge1/2$. The Turán complement formulation is $T(40,38,28)$ under the $T(v,v-t,v-k)$ convention of the 1995 paper. [Horák–Sauer](https://combinatorialpress.com/article/ars/Volume%20033/volume-33-paper-26.pdf) · [Shiloach–Vishkin–Zaks](https://doi.org/10.1016/0012-365X(82)90082-6)
- In the edge-coloring formulation the question is whether $K_{40}$ admits an edge coloring with at most 15 colors such that each color is incident to at most 12 vertices. A block cover assigns each edge a color from a covering block, and a coloring yields a block for each color's incident vertices. The $s=1$ formulation appears in *The power of many colours*, whose small-color exact results do not include this instance. [Forum of Mathematics, Sigma](https://doi.org/10.1017/fms.2024.120)
- Hall, Horsley and Stinson identify the all-to-all comparison limit with the optimal fractional matching load and a minimum over ratios $k/v$ with specified block count. These formulations allow weights or a freely chosen number of points. They do not directly decide the 40-point cardinality constraint. [Hall–Horsley–Stinson, §3](https://arxiv.org/html/2309.00213)
- The November 25 source audit and this follow-up found no sharper result at $(40,12,2)$ or earlier classification of the whole fixed ratio after searches under exact parameters, bounded clique covers, pair-covering systems, all-to-all comparison and complementary Turán notation. The 1986 Todorov proceedings, full 1989 Todorov paper, and full 1979 Mills paper remain gaps. The source review establishes no claim of historical priority. [Todorov 1989 publisher record](https://doi.org/10.1007/BF02124682) · [Mills 1979 volume](https://combinatorialpress.com/ars/vol8/)

## Replay

Run `py -3 -B verify.py` from this directory. The standalone standard-library checker reconstructs the upper witnesses for $n=1,2,3,4,5,6,7$, checks the distinct blocks and the induced unordered pair set, and verifies the shared support needed for addition. The lower-bound arguments and historical citation are given above.

Local replay passed with 45, 190, 435, 780, 1,225, 1,770 and 2,415 pairs covered at the respective sizes. The replay took 0.271 seconds of measured command wall time and printed 0.000000 seconds of timed Python body CPU at the available timer resolution. No solver ran.

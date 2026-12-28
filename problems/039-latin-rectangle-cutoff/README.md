# A Sharp Height Threshold for Cubic Imbalance in Latin Rectangles

**039 · [Read the article](paper/paper.pdf) · [Statements in Lean](Statement.lean)**

At width $n$, heights up to $3n/5$ have minimum imbalance of order $n^3$ uniformly once the height is at least two. At height exactly $2n/3$, the minimum divided by $n^3$ can tend to zero along a sequence of widths. The dividing slope is $\tau=6/\pi^2$.

In a $k\times n$ Latin rectangle, each symbol appears once per row and at most once per column. For each unordered pair of symbols, add their column distances over all rows. The **imbalance** is the sum over pairs of the absolute differences between those totals and $k(n+1)/3$. The **score** is the imbalance divided by $n^3$.

## What happens at the threshold

* [The uniform bound](formal/JointResult.lean) holds for all sufficiently large widths and all $2\le k\le an$ exactly when $0<a<\tau$, among positive slopes $a$. At equality there are rectangles with $k/n$ approaching $\tau$ from below and score tending to zero.
* [The rational construction](formal/JointRays.lean) treats $\tau<u/v<1$. Fix $m,C$ before choosing the tolerance. Write $B(m)$ for the [number of primitive residue pairs](formal/Grid.lean) modulo $m$. For every sufficiently large prime $p$, both height prescriptions give $k=B(m)(p-1)/2$ at the same width $n=C(p-1)/2$, with $k/n=u/v$. The width need not be prime.
* [The two roundings](formal/LatinRoundRay.lean) treat real $1/2\le a<1$. For each prescription $k=\lfloor an\rfloor$ and $k=\lceil an\rceil$, the liminf of the minimum score over widths lies in $[0,\frac23\max(\tau-a,0)]$. Both liminfs vanish at equality and above.

For $\tau\le a<1$, [paired sequences](formal/LatinRoundLimits.lean) use a common height $k$ at widths $s=\lceil k/a\rceil$ for the floor prescription and $t=\lfloor k/a\rfloor$ for the ceiling prescription. These widths can differ by one. For example, $a=7/10$ and $k=3$ give $s=5$ and $t=4$. On both selected sequences the scores tend to zero. For $\tau<a<1$, the proof also gives $n\,\mathrm{score}^{256}\le K(a)$ for one positive constant $K(a)$. The assertion at equality is qualitative. These are subsequence results.

## Checking the score and proof

A row in the [formal model](formal/LatinSpec.lean) sends each symbol to its column. Invert each displayed row before entering it. To check small examples from this directory, run

```sh
python3 -I -B -X utf8 verification/physical.py
```

The [29 statements](Statement.lean) match the [theorem inventory](formal/theorem-contracts.json). The [proof guide](formal/README.md) gives the replay commands and explains the scope of the checks.

[Credits and licenses](CREDITS.md) · `latin-rectangle-cutoff-v1.0.0` · 28 December 2026

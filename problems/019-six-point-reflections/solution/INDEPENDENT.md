# Independent scope and equality audit

Checked December 11, 2026. The claim concerns six distinct integers with no
nontrivial three-term arithmetic progression and all 36 labelled expressions
\(2a-b\). The diagonal contributes the six original points, disjoint from
the off-diagonal image. For example, \(\{0,1,3,7,9,12\}\) gives 26 values,
20 if the diagonal is omitted and 11 if only \(a<b\) is permitted and the
diagonal is omitted. The set \(\{0,1,2,3,4,5\}\) gives 16 values and shows
why the progression-free hypothesis is necessary.

The equality statement has exactly four classes under rational affine
equivalence. Every integer minimizer is an integer translate and nonzero
integer dilate of exactly one listed representative. The condition on
integer affine images is directed. For example, an image with multiplier
2 need have no inverse with integer multiplier. `Inequivalence.lean`
also proves uniqueness of the representative for an arbitrary minimizer.
The parameter descent uses zero and a consecutive pair in the source.
The pairs used for the four representatives are \((0,1),(0,1),(2,3),(5,6)\).
For primitive source and target shapes a unit difference in the target
forces multiplier \(1\) or \(-1\), and the endpoint bounds force the
corresponding translation. `extremalShape_pairwise_int` and
`extremalShape_pairwise_rat` both passed exact expanded type checks and the
axiom audit under Lean 4.36.0, with only `propext`, `Classical.choice` and
`Quot.sound`.

`FiveStatistics.lean` checks that the catalogue has 144 distinct lists and
that each is a strictly increasing, primitive five-point list beginning
at zero, progression-free, with at most 21 reflections and all points in
\([0,24]\). A listed set attains diameter 24. There are 2, 28 and 114
normalized lists with exactly 19, 20 and 21 reflections. The separate
expanded type and axiom audit passed. The length and distinctness check
has no axiom dependencies, and the other checks use only the three
standard axioms above. The measured local replay was 22.46 seconds and
the audit took 29.06 seconds.

The compiled `five_rigid` declaration passed a separate expanded contract
check over arbitrary `Finset ℚ` with five elements, progression-freeness
and at most 21 reflections. Combining it with the audited validity
declaration also checked a biconditional for affine images of catalogue
members. This replay took 11.03 seconds and reported the same three
standard axioms for the coverage theorem.

The final numbered `Reflection019.lean` was separately compiled against
the completed collision-multiplicity blocks. An expanded contract audit
checked the Cartesian-square image, the progression-free hypothesis, the
literal four representative sets and the unique index with signed
nonzero integer scale. The audit also checked the expanded five-point
coverage contract. All six audited declarations used only `propext`,
`Classical.choice` and `Quot.sound`. The final umbrella compilation took
7.62 seconds and the contract audit took 7.77 seconds on this local replay.

## Independent computations

The replay `python -B checks/independent_classification.py` from the problem directory
used Python 3.14.5. It does not import the project's other exact search
scripts or call Lean. Its recorded run took 3.179 seconds elapsed and
3.172 seconds of CPU time.

| Check | Outcome |
| --- | --- |
| Direct primitive five-point search through diameter 28 | All 144 entries of the displayed catalogue reproduced. Its largest diameter is 24. |
| Five-point collision quotient enumeration by fraction-free row elimination | Examined 990 row pairs and 14,190 row triples. Excluded 160 deficient two-row systems by sign or progression tests and recovered all 144 bases without a diameter cutoff. |
| Independent affine-law sweep on those 144 bases | 13,092 rational crossings, including 720 repeated-point cases and 3,302 progression cases. Exactly 9,070 were eligible, with 4,254 nonintegral extension parameters. |
| Eligible affine-law sweep | Minimum 26, with 20 base/crossing ties. These reduce to the four representatives. |
| Independent crossing-multiplicity count | 1,518 base/crossing pairs passed the multiplicity threshold. All 20 ties survived. |
| Direct six-point search through diameter 40 | 658,008 inputs, of which 333,330 were progression-free. It found 17 raw ties and the same four distinct classes. |
| Large translated and reflected controls | All four classes still gave 26 after sending every coordinate \(x\) to \(10^{18}-997x\). |

In the independent affine-law sweep, the intercept collections for slopes
\(-1,0,1,2\) are respectively \(2B,R(B),\{0\},-B\), where \(B\) is the
five-point base. I intersected only laws of different slopes, reduced the
intersection coordinates as fractions, then multiplied each sample by
its reduced denominator before counting the reflections directly. The
control \(B=\{0,2,3,7,8\}\), extension \(z=-1/2\), is progression-free and
has 27 reflections. It exercises a genuine nonintegral parameter that
would be omitted by an integer-only extension scan.

The multiplicity test counts unordered pairs of distinct affine laws that
coincide at each candidate. I independently recomputed the multiplicities
from the fibers of all evaluated laws. A fiber of size \(m\) contributes
\(\binom m2\) crossing pairs and loses \(m-1\) distinct values. For a base with
\(N\) laws, at least \(N-26\) crossing pairs are necessary to have at most
26 physical reflections. Of the 13,092 base/crossing pairs, 1,518 meet this
threshold. The checker still examines the unpruned list, asserts that all
20 equality cases pass the gate, and independently verifies each crossing
multiplicity by its fibers.

## Coverage review

For a reflection value with \(m\) off-diagonal preimages, at most \(2m+2\)
of the six deletions retain the value. When \(m=1\), its sole ordered pair
rules out exactly two deletions. When \(m\ge2\), the bound is at least six.
At most 26 full reflections leave at most 20 off-diagonal values, while
the total multiplicity is 30. This bounds the sum of deletion image sizes
off the diagonal by 100. An assumption of at least 17 for every deletion
would give at least 102. A deletion therefore has full reflection size at
most 21. Checking all six deletions of the four representatives produced
minima 19, 20, 20 and 20, and also produced some deletions of size 22.
The lemma asserts existence of a suitable deletion.

After affine normalization of that deletion, the extra coordinate can be
rational. Distinct laws of equal slope have distinct intercepts so never
meet. All nonzero slope differences have absolute value 1, 2 or 3, so
multiplication by six suffices to transfer every possible collision back
to integer tests. In `SixCatalogue.lean`, the twelve blocks cover the
catalogue by offsets 0, 12, through 132, each of length 12. There is no
diameter cutoff on the six-point argument. The direct searches above are
controls. For the unbounded five-point check, I derived the 45 possible
nonzero mixed-sign collision rows from the labelled off-diagonal outputs.
If the quotient by the currently imposed rows has at least 17 distinct
outputs, a physical realization with at most 16 must introduce a collision
between different quotient classes. This raises the rank. One-row
quotients all have at least 17 classes. The rank-two exceptions force a
nonpositive gap or a progression, so any surviving realization reaches
rank three. Each rank-three kernel in four gap coordinates gives a unique
projective ray. Eliminating three pivot columns by common integer
multiples gives the ray without a coordinate cutoff. The separate
catalogue-based six-point sweep then tests this same list of bases by the
affine laws described above.

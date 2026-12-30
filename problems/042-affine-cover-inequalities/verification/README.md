# Checking the examples and the lower-bound table

From the problem directory, run these standard-library programs with Python 3.11 or newer, with assertions enabled.

~~~sh
python3 -I -B -X utf8 verification/physical.py
python3 -I -B -X utf8 verification/comparisons.py
~~~

On Windows substitute `py -3` for `python3`. From this directory omit the `verification/` prefix. The programs write only to standard output. The [Lean replay](../formal/README.md) checks the output digests as well.

## Finite sets

[physical.py](physical.py) tries actual subsets of the candidate indices in increasing order of cardinality. It checks weights separately. One construction labels the Fano points cyclically and uses lines $\{i,i+1,i+3\}$ modulo seven. The other uses the nonzero binary three-vectors and dot product from Example 4. Both give a minimum of three. The program checks cloning, disjoint copies and the consequences of repeating one label. The rank-six example has ratio $9/5$ and still satisfies the affine inequality.

With 13 people and meeting size nine, all 715 four-person groups fit in the ten meetings in Section 4. Removing the last meeting or replacing it by a repeated meeting leaves 56 groups without a common meeting. An example is $\{0,1,2,11\}$ in the code's labeling. The minimum number of people collectively missing every meeting falls from five to four.

After one tight choice in the seven-point example, keeping the old charges for six quarter-weight traces gives only $213/8$. Restarting with the three pairs at halves gives $111/4$. Adding the point allowance $3(19/4)$ gives exactly 42, the amount required for two choices. A smaller allowance fails on this same input.

## Integer arithmetic

[comparisons.py](comparisons.py) computes the exact rational coefficients from the recurrence for $F_r$. Separately it computes the integral lower approximations $p_r$ and checks the margin at two consecutive candidate numbers of meetings. Only a **strictly positive** margin rules out a candidate. At $(13,9,4)$, scale 21 gives margins 16 and 0. Scale $10^{12}$ gives $761904761872$ and $-32$. Both rule out nine only.

At index 52 and parameters $(1975,1875,75)$, the rational lower bound before taking a ceiling lies strictly between 1022.089863 and 1022.089864. The scaled test excludes 1022. A separate check lifts 1023 to 3744 by 25 steps and runs the inverse floors from 3743 back to 1022. This last calculation checks the rounding threshold. Whether 3744 meetings suffice is a separate question.

The lines headed `point, CM, split, fourth` give the first four comparison columns after the strength in Table 1. The split uses the [degree-three hypothesis](../PRIORITY.md) as a separate input. The program checks a short derivation at strengths 37 and 100 against the full iteration. It tests the minimum in the two-branch rule with three meetings on eight people, omitting disjoint pairs. Every pair attends some meeting. Using a maximum instead would require at least six meetings. Using the degree-three bound without its hypothesis would require eleven meetings on the valid ten-meeting example.

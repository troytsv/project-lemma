# Exact periods and starting rows for Bala polynomials

How long is the shortest repeating block of values of a polynomial sequence modulo an integer? How early does it begin? For Bala’s two families and their extension to every positive spacing, a calculation at each prime power gives both numbers. It also tells us whether **any proposed shift and starting row work together**.

[Read the paper](paper/paper.pdf) · [See the 17 Lean statements](Statement.lean) · [Run the checks](formal/VERIFICATION.md) · [Review the evidence](PUBLICATION.md)

## Why the output matters

A row of [A340882](https://oeis.org/A340882) lists polynomial coefficients starting at the constant term. Evaluate at $q=2$. The base is $c=1+q=3$, so row 1 gives $1$ and row 2 gives $(3^2-1)\cdot1+3=11$. Reduce the results modulo a chosen number.

| Modulus | Shortest repeating block, starting at row 1 | Period of the two recurrence coefficients |
| ---: | --- | ---: |
| 5 | 1 | 2 |
| 25 | 1, 11, 11, 16, 6, 6, 11, 6, 1, 16 | 10 |
| 65 | 1, 11, 51 | 6 |

Modulo 5 the two alternating steps are $x\mapsto -2x+3$ and $x\mapsto1$. Both fix 1. Modulo 65 the third step sends 51 to $13\cdot51+53=716\equiv1$. The next step has multiplier 60 and added term 16, different from the initial pair 8 and 3. Waiting for all the terms in the recurrence to reset would miss the three-step cycle.

## From a finite sum to the shortest period

Choose an integer base $c$, positive spacing $t$, and modulus $N\ge1$. Put $b=c^t$, $w_k=c^k b^{\binom{k}{2}}$. The positive-index rows are

$$
a_n=\sum_{k=0}^{n-1} w_k\prod_{j=k+1}^{n-1}(b^j-1).
$$

With $c=1+q$, spacings 1 and 2 give the triangular and square exponents in [A340880](https://oeis.org/A340880) and [A340882](https://oeis.org/A340882). At $q=1$ we obtain the row sums [A340881](https://oeis.org/A340881) and [A340883](https://oeis.org/A340883). The proof uses the finite formulas. Page 8 explains the different exponents in the printed series headings.

For each prime $p$ dividing $N$, take the largest power $P=p^a$ dividing it. Compute the following pair of integers. Only residues are reduced modulo $P$.

* **If $p\nmid c$**, start at row 1. Take $j=\operatorname{ord}_P(b)$, the first positive power returning $b$ to 1. The period is $j\operatorname{ord}_P(w_j)$, except when $b=-1$ and $c^2-2c+2=0$. In that case the output is $(c-2)^{n-1}$ and the period is $\operatorname{ord}_P(c-2)$. The two answers can agree, as for $t=1,c=4,P=5$.
* **If $p\mid c$**, the period is 1 when $P=2$ and 2 otherwise. For $1\le n\le a$ test $c^{\min(tn,n+t\binom n2)}$. Substitute $2c$ at $(t,n)=(1,1)$ and $c^5$ at $(2,2)$. Discard as many rows as the last index where the test is nonzero, or zero rows if every test vanishes.

Take the **maximum** discarded length $S$ and the **least common multiple** $D$ of the periods. For $N=1$, use $S=0,D=1$. A shift $e>0$ works for every row $n>m$ exactly when $m\ge S$ and $D\mid e$. The earliest row is $S+1$. Even a longer shift cannot begin earlier.

## Where the converse comes from

The original sum gives $a_{n+1}=(b^n-1)a_n+w_n$. For a prime power coprime to the base, compare the first five rows with their shifts. Subtracting four recurrence steps forces both coefficients to return, up to the geometric case. Page 3 shows how to do the cancellation in a ring with zero divisors. At other prime powers the last failure of $a_{n+1}=-a_n$ detects the start. For example, modulo 4 at $t=1,c=2$, the output repeats 1, 3 immediately, although the pair changes from $(1,2)$ at row 1 to $(3,0)$ at row 3.

For the square family the exceptional component is limited to 5. Varying the spacing permits cancellation at **every positive power of five**. At $P=25$, take $c=8,t=10$. The values $1,6,11,16,21$ repeat with period 5 while the coefficients take ten steps. Page 5 constructs examples with least periods $5^{a-1}$ and $2\cdot5^{a-1}$ at every $5^a$.

At an **odd prime power** $P$ coprime to $c$, the period can drop only by a factor of two. Pages 6 and 7 give two ways to find every such case.

* Fix the spacing. It must be twice an odd number $u$. Two integers computed from $u$ give the possible moduli by divisibility and the one possible residue of the base for each modulus.
* Fix the modulus. Compute $d=\operatorname{ord}_P(-4)$. If $d$ is odd and $P$ divides the integer $K(d)$ on page 6, the working spacings are exactly $2d$ times a positive odd number. Otherwise there is no shortening.

For example, modulo 29 at spacing 14, the base 18 gives seven repeating rows while the pair needs fourteen. Lifting the base to 801 modulo 841 and multiplying the spacing by 29 gives periods 203 and 406. Keeping the spacing at 14 gives 406 for both. The two general rules and the lifting result have Lean proofs. The additional list of possible lengths across different moduli uses [Grechkoseeva’s primitive divisor theorem](https://arxiv.org/pdf/2504.04729#page=2). The two Lean statements for that list take the cited result as an explicit hypothesis.

## What was known and what changes

[NOELOO6](https://github.com/NOELOO6/lean-conjecture-proofs/blob/55c942a86603086392c87d650e11d7d4fe08468b/Conjectures/BalaRows.lean#L17-L80) establishes eventual repetition for general spacing. [Wentao Li](https://github.com/VictorLiwentao/fc-palomar-proofs/blob/91184b57cd62e2c45671e19c855e112127da2991/FCPalomar/OeisA340882/Solution.lean) determines the exact square-family preperiod and proves that the least period of the square row sums divides every eventual shift. The [source comparison](PRIORITY.md) credits earlier existence, upper-bound and order results. The question here asks for all admissible shifts of the actual rows. Historical priority remains unresolved.

For a proposed starting row and shift, factor the modulus once and apply the tests above. This avoids listing an entire cycle, which can be longer than the modulus. Lemma 2 applies to two arbitrary units in a commutative local ring. Finiteness guarantees a pure period in the preceding argument. Four matches are insufficient for arbitrary units. With $b=39,c=58$ modulo 79, the first four outputs match those 109 places later, but the fifth changes from 40 to 0. Here $b$ lies outside the powers of $c$. Whether four suffice for $b=c^t$ remains open here.

**Locator correction.** The [verification guide](formal/VERIFICATION.md) lists the modulo 79 example under “Are five comparisons needed?” in the row `five-comparisons-sharp`. In the [paper, page 8](paper/paper.pdf#page=8), look under “Concluding remarks”.

**Rebuilding version 1.0.5.** Use the guide’s pdfLaTeX and BibTeX commands with `SOURCE_DATE_EPOCH=1798459200` and `FORCE_SOURCE_DATE=1`. The Tectonic note describes an earlier build.

Troy Valiyaparampil directed the investigation. [AI contributions](../../AI_DISCLOSURE.md) are detailed in the paper.

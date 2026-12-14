# Exact periods and starting rows for Bala polynomials

[Paper 021](https://troytsv.github.io/project-lemma/papers/021/) · [Challenge](Bala021Comparator/Challenge.lean) · [Solution](Bala021Comparator/Solution.lean) · [Sources and credits](formalization.yaml)

## Which shifts repeat the values?

Take an integer base $c$, a positive spacing $t$, and a positive modulus $N$. The row values are

$$
a_n=\sum_{k=0}^{n-1} c^{k+t\binom{k}{2}} \prod_{j=k+1}^{n-1}(c^{tj}-1),\qquad n\ge1.
$$

At $c=1+q$, the spacings 1 and 2 give Peter Bala’s finite formulas in [A340880](https://oeis.org/A340880) and [A340882](https://oeis.org/A340882). Taking $q=1$ gives the row sums [A340881](https://oeis.org/A340881) and [A340883](https://oeis.org/A340883). The paper discusses the distinct series headings separately.

The first theorem in the Challenge tests every proposed start and shift. Discard $m$ rows. A positive shift $e$ works for all $n>m$ precisely when $m\ge S$ and $D\mid e$. The definitions `discarded` and `period` compute $S$ and $D$ at the prime powers of $N$, then take the maximum and least common multiple. They give $S=0$ and $D=1$ when $N=1$.

For example, at $c=8$, $t=10$ modulo 25, the values repeat $1,6,11,16,21$. But the pair

$$
(c^{tn}-1,\ c^{n+t\binom{n}{2}})
$$

takes ten steps to repeat. Its entries multiply $a_n$ and supply the added term in $a_{n+1}$. Tracking the pair alone would miss the five-step period.

## What the eight statements prove

| Statement | Result |
| --- | --- |
| `exact_period` | Theorem 1 gives both directions and positivity of $D$. |
| `five_comparisons` | In Lemma 2, five matching rows force the two coefficients to reset or satisfy the stated exceptional identities. The multiplier base can be an independent unit in a commutative local ring. |
| `four_insufficient` | At independent bases 39 and 58 modulo 79, shift 109 matches four rows and fails at the fifth. The constrained case $b=c^t$ remains open here. |
| `powers_of_five` | Theorem 3 gives a base for every $5^a$, $a\ge1$, at spacing $2\cdot5^{a-1}$. The two periods are $5^{a-1}$ and $2\cdot5^{a-1}$. |
| `shortening`, `half_period` | For unit bases at odd prime powers, Theorem 4 gives a congruence test for shortening. In those cases the output has odd period $\operatorname{ord}(-4)$ and the pair needs twice that period. |
| `lifting`, `unique_residue` | Theorem 5 lifts shortening modulo an odd prime $p$ to $p^{j+1}$ at spacing $tp^j$ and proves the converse. The base residue at each power is unique. |

The proof of [Lemma 2](Bala021/Rows.lean) compares four consecutive recurrence steps. Its [elimination argument](Bala021/Pilot.lean) avoids cancelling a possible zero divisor. For a prime dividing the base, the [last failure of sign alternation](Bala021/NilDefect.lean) detects the start. The [global proof](Bala021/Global.lean) recombines the local results.

## Prior work and scope

[NOELOO6](https://github.com/NOELOO6/lean-conjecture-proofs/blob/55c942a86603086392c87d650e11d7d4fe08468b/Conjectures/BalaRows.lean#L17-L80) gave the common spacing, recurrence and eventual periodicity. [Wentao Li](https://github.com/VictorLiwentao/fc-palomar-proofs/blob/91184b57cd62e2c45671e19c855e112127da2991/FCPalomar/OeisA340882/Solution.lean) obtained the exact square-family preperiod. For square row sums Li proved a totient period, divisibility of all eventual shifts by the least period, and a coprime lcm law. Paper 021 computes the periods explicitly for every positive spacing. The [comparison of prior results](https://github.com/troytsv/project-lemma/blob/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/021-bala-row-periods/PRIORITY.md) makes no claim of historical priority.

The paper also lists realizable shorter lengths across varying moduli. Those two implications assume a result of [Maria Grechkoseeva](https://arxiv.org/pdf/2504.04729#page=2) in the Lean sources. They fall outside the eight statements here.

## Replay

Run `lake build` in this directory with Lean 4.36.0 and the pinned Mathlib dependencies. The Challenge imports Mathlib alone and leaves eight proof holes. The Solution repeats those definitions and statements and applies the proved results. The [configuration](comparator.json) selects the eight results.

The 27 modules in [Bala021](Bala021/) preserve the [released proof bodies](https://github.com/troytsv/project-lemma/tree/a7c26300fd39412d0680d2f9af8941a2a9190a9f/problems/021-bala-row-periods/formal). The port makes imports public, exposes definitions, uses Mathlib’s full module name for the local-ring instance and omits diagnostic print commands. Troy Valiyaparampil directed the research. OpenAI Codex developed the mathematics, wrote the proof and paper, and prepared this comparison. This repository snapshot uses the [MIT license](../../../LICENSE). The [paper](https://github.com/troytsv/project-lemma/releases/tag/bala-row-periods-v1.0.3) uses CC BY 4.0.

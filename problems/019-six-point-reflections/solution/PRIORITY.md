# Prior results and the scope of the six-point classification

## Prime fields and single-point deletion

The 12 December 2026 comparison covered sums of dilates, inverse additive problems, reflection sets, rectification, progression-free sets, single-element deletion, unique sums and restricted critical pairs. The question concerns a single six-element set with no nontrivial three-term progression. We minimize the full image of its ordered pairs under (a,b) ↦ 2a−b, including the diagonal. For deletion we remove the same point from both positions.

[Lev, Theorem 1 (2008)](https://doi.org/10.1007/s00493-008-2299-8) supplies an order-three Freiman model in the integers for six points at primes above 243. Together with the [earlier integer theorem](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v1.0.1) this gives the numerical minimum there. The [guide](../GUIDE.md) explains the rigidity needed to recover the affine classes. The present contribution includes the full low-prime classification, the last failures at 47 and 67, the sharp thresholds 53 and 71 and the uniform deletion result.

- [Conlon and Lim, Theorem 1.1 (2024)](https://arxiv.org/pdf/2409.17112v1#page=2) consider fixed density with dilation tending to infinity. Here the cardinality and coefficient are fixed.
- [Zhang and Li, Theorem 1.1 and Table 1 (20 September 2026)](https://arxiv.org/pdf/2609.23343v1#page=4) require two distinct sets in a restricted sumset equality. [Li, Long and Liang, Theorem 4.8 (26 November 2026 revision)](https://arxiv.org/pdf/2609.10148v4#page=8) assume a restricted critical pair. Their necessary bound of 3|B|−1 is 17 for a six-point B and requires a partner. We assume no partner.
- [Plagne (2001)](https://doi.org/10.1006/jnth.2000.2592) studies the order of an asymptotic additive basis after deleting one element. [Bedert (2024)](https://doi.org/10.1007/s00493-023-00069-w) studies ordinary sums with unique representations. [Bollobás, Leader and Tiba (2025)](https://doi.org/10.1007/s11856-025-2736-z) give lower bounds on the sumset retained after shrinking one summand. Our result guarantees an upper bound for the best deletion from both arguments of the same signed form.

No matching full classification or synchronized deletion result was located in the sources examined. The earlier search of the Left to Solve registry was incomplete. Historical priority remains open to correction. Independent human peer review is pending.

## Earlier integer review

Checked 11 December 2026. The target is the minimum of
\(R(A)=\{2a-b:a,b\in A\}\) over six-element subsets of \(\mathbb Z\)
with no nontrivial three-term arithmetic progression, together with the
minimizers up to translation and nonzero scaling when both sets are integral.
The strongest numerical consequence of the published results verified here is
\(|R(A)|\ge20\). I found no source proving the sharp value 26 or
classifying its equality cases. Historical priority remains open. The
[integer paper](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v1.0.1/six-point-reflections-v1.0.1.pdf) proves its classification for every input diameter.

### Applicable earlier results

- Hamidoune and Plagne's proof partitions a primitive set into residue classes
  to show \(|A+t\cdot A|\ge3|A|-2\) for integral \(|t|\ge2\).
  Plagne explicitly states the signed form in equation (2). Set \(t=-2\)
  and negate the output. The value is 16 at card six, with no
  progression-free hypothesis. [Hamidoune–Plagne, proof of Theorem 1, p. 150](https://www.impan.pl/shop/en/publication/transaction/download/product/82955#page=4) · [Plagne, Eq. (2)](https://arxiv.org/pdf/1104.1997#page=1)
- Lev and Smeliansky's Theorem 6 is stronger after parity splitting. Normalize
  \(\min A=0\), \(\gcd A=1\), and write \(L=\max A\), so both parity
  classes \(A_r\) are nonempty. Put \(C_r=\{(r-b)/2:b\in A_r\}\)
  and \(m_r=|A_r|\). The parity-\(r\) part of \(R(A)\) is
  \(2\cdot(A+C_r)-r\). The joint difference gcd of \(A,C_r\) is 1 and
  \(\operatorname{diam}C_r\le L/2<L\), so the theorem's normalized
  diameter is \(L\), the equal-diameter indicator is 0 and its lower
  bound is \(m_r+\min(L,6+m_r-2)\) if \(m_r\ge2\).
  A three-progression-free six-set has \(L\ge9\). For a compact finite
  verification, if there were six points in \([0,8]\), the disjoint
  triples \((0,1,2),(3,4,5),(6,7,8)\) require exactly one omission
  apiece. The triples with difference 3 partition \([0,8]\) by residue
  modulo 3 and require one omission apiece too. Thus the omissions take
  six forms \(\{i,3+j,6+k\}\) for a permutation \((i,j,k)\) of
  \((0,1,2)\). In permutation order
  \(012,021,102,120,201,210\), triples surviving those omissions are
  \((1,2,3),(1,2,3),(0,2,4),(0,2,4),(0,4,8),(1,3,5)\).
  Thus each nonsingleton contributes at least \(2m_r+4\). A singleton
  contributes exactly 6, also \(2m_r+4\). Summing gives 20.
  [Lev–Smeliansky, Theorem 6, p. 90](https://www.researchgate.net/publication/269001358_On_addition_of_two_distinct_sets_of_integers) · [Journal record](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/70/1/108517/on-addition-of-two-distinct-sets-of-integers). For a \(2+4\) parity split, the 2-class gives at least 9 instead of 8. Two translates of a six-point progression-free set overlap in at most 3 points, since the pairs with any one positive gap form a matching. This gives 21 in that parity split.
- Freiman, Herzog, Longobardi, Maj and Stanchescu's Theorem 4(b) concerns
  \(|A+2\cdot A|<4|A|-4\). At six points its assumption is strict
  inequality \(|A+2\cdot A|<20\). Their Theorem 6 treats the positive coefficient
  \(r\ge3\). Neither conclusion gives a lower bound of 26 at coefficient
  \(-2\). Their parity/diameter argument adapts at the level of individual
  summands and is related to the preceding bound. The Bhanja–Chaudhary–Pandey
  abstract treats \(A+r\cdot B\) for positive integer \(r\), including a
  two-set extension of the small positive-dilate inverse theorem. Its input
  can express our signed sum by taking the undilated set to be \(-A\).
  The accessible abstract does not state the full two-set inverse range,
  and I could not verify the full text. The later Kaur–Singh Theorem 1
  requires \(k\ge3\) and gap hypotheses, and Theorem 2 uses \(3\cdot B\).
  [Freiman et al., Theorems 4 and 6](https://arxiv.org/pdf/1303.3053#page=7) · [Bhanja et al., abstract and publication record](https://doi.org/10.4064/aa170623-25-6) · [Kaur–Singh, Theorems 1 and 2, p. 100](https://www.numdam.org/item/10.5802/crmath.537.pdf#page=3).
- Both signs deserve direct comparison. Nathanson's *Inverse problems for
  linear forms over finite sets of integers* treats positive coefficients and
  unrestricted sets. Nathanson, O'Bryant, Orosz, Ruzsa and Silva's *Binary
  linear forms over finite sets of integers* covers both signs. Its
  Theorem 2(iii) identifies the small-cardinality possibilities for \(2x\pm y\)
  on three integers. The only progression-free equality orbit at that
  size is \(\{0,1,3\}\) with eight values. Theorem 4 compares
  \(ux+vy\) against \(ux-vy\) on constructed sets and is not a six-point
  lower bound. In the present six-point domain
  \(A=\{0,1,3,4,9,13\}\) gives 27 for the plus sign and 28 for the
  minus sign, verified by direct enumeration. [Nathanson, abstract and Theorem 1](https://arxiv.org/pdf/0708.2304) · [Nathanson et al., Theorems 2 and 4](https://arxiv.org/pdf/math/0701001#page=4).
- Bukh's asymptotic coefficient-sum theorem and Conlon–Lim's algebraic
  extension permit negative coefficients, but optimize the leading
  coefficient over unrestricted large sets. Conlon–Lim's prime-field
  work is a different parameter regime. Hegarty–Ognissanti's recent
  one-sided dilate estimate is for \((4\cdot A-A)\cap\mathbb Z_{\ge0}\)
  and supports their asymptotic density question. Schoen's lower bounds
  for progression-free sets have \(A+A\) and \(A-A\) as the target sets.
  These did not supply a six-point inequality or equality test.
  [Bukh](https://doi.org/10.1017/S096354830800919X) · [Conlon–Lim, algebraic dilates](https://arxiv.org/abs/2508.18586) · [Conlon–Lim, prime-field dilates](https://arxiv.org/abs/2409.17112) · [Hegarty–Ognissanti, §5](https://arxiv.org/pdf/2611.41617#page=9) · [Schoen, Theorems 1–3](https://doi.org/10.1007/s11139-025-01157-9).
- The same expression appears in progression saturation. Csajbók–Nagy
  Definitions 1.5–1.8 and Remark 1.7 recognize progression-freeness as
  \((2,-1)\)-avoidance. Their Theorem 1.11 studies the fewest points needed
  for reflection coverage of a prescribed finite cyclic group, with or
  without avoidance. Their \(a((2,-1),G)\) minimizes the cardinality of the
  input under full coverage, whereas this problem fixes card six and
  minimizes the image over the integers. The Stanley-sequence notion
  of coverage uses \(2y-x\) with \(x<y\), most often to require coverage
  in a specified interval or group. The project image uses both
  orientations and includes the diagonal. [Csajbók–Nagy, Definitions 1.5–1.8 and Theorem 1.11](https://arxiv.org/html/2401.06283v3) · [Moy–Rolnick, §2](https://arxiv.org/abs/1502.06013).

### Relationship to the restricted-sumset work and catalogue evidence

Li–Long–Liang v4 Theorem 4.8 starts with a critical prime-field pair
\((A,B)\) with ordinary sumset of size \(p-1\) and
\(|A|+2|B|\le p+1\). It necessitates progression-freeness of \(B\) and
\(|2\cdot B-B|\le3|B|-1\). Theorem 4.9 treats \(|B|=3\) under the
stated size conditions, and Remark 4.10 only mentions bounds with
\(|B|\le5\) for the corresponding unrestricted finite checks beyond the
three-point case. Zhang–Li Theorem 1.1 and Table 1 classify nonempty
distinct mixed restricted critical pairs in prime fields. Neither starts
with an arbitrary six-point integer set. Project Lemma 004's published
integer expansion gives \(3|B|=18\) here. Its sharper cardinality-specific
reflection theorems concern five-point prime-field sets. [Li–Long–Liang v4, §4.2](https://arxiv.org/pdf/2609.10148v4#page=8) · [Zhang–Li v1, Theorem 1.1 and Table 1](https://arxiv.org/pdf/2609.23343v1#page=4) · [Problem 004 exact contracts](https://github.com/troytsv/project-lemma/blob/sparse-critical-sumsets-v2.0.1/problems/004-sparse-critical-sumsets/formal/theorem-contracts.json).

Left to Solve's documented public API returned 12 entries for
`progression-free`; all 12 were inspected. None states the problem.
The site search for `sums of dilates` was broad and ranked unrelated
sum problems in its initial display. The related arXiv record
`arxiv-2609.10148` labels a kernel-checked Lean refutation as known. Its
witness uses two sets of sizes 4 and 5 modulo 11 and refutes the broad
Liu–Qian statement. The record and actual proof were read on this date.
Indexed LeanOpenProblems, Formal Conjectures, mathlib and MathOverflow
searches yielded no exact result. The Palomar and OEIS direct search
endpoints were unavailable to the web fetcher. This review establishes
no result about their complete contents. [Left to Solve public API query](https://lefttosolve.com/api/problems?q=progression-free&limit=16) · [Related record](https://lefttosolve.com/p/arxiv-2609.10148) · [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2609.10148.lean) · [LeanOpenProblems](https://github.com/epoch-research/LeanOpenProblems) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures).

Other query terms included literal `2A-A`, `A-2A`, `2a-b`, and `2x-y`,
with `six elements`, `six-point`, `26 distinct`, `reflection`,
`progression-free`, `binary linear forms`, `small tripling`, `sums
and differences of dilates`, `inverse sumset`, `(2,-1)-avoiding`, and
`Stanley sequences`. Exact candidate representative strings were also
searched. The mathematical conclusion for any later checked result should
state the precise six-point scope and describe historical priority as
undetermined.

### Bounded cross-check

An independent JavaScript loop visited every sorted six-set with minimum
0 and maximum at most 32. It tested progression-freeness by all ordered
pairs with distinct entries and counted the 36 expressions by exact integer
sets. Of 84,326 progression-free inputs, 12 achieved 26 and none had
fewer reflections in this range. After dividing by the gcd and identifying
endpoint reflection, the results have representatives
\(\{0,1,3,7,9,12\}\), \(\{0,1,4,6,9,10\}\),
\(\{0,2,3,7,8,10\}\), and \(\{0,2,5,6,9,11\}\).
This verifies upper-bound examples, and the diameter cutoff is specific
to the cross-check.

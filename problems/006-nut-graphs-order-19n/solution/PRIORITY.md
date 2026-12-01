# Priority review

Checked 2026-12-01 UTC. The proved result is an explicit nut graph of order \(19n\) with two vertex orbits and three undirected edge orbits for every odd \(n\ge3\). The construction settles the fifteen entries divisible by \(19\) in Rozman–Šparl's Table 5. The first entry, \(2839=17\cdot167\), lies outside the family.

## Source of the construction

Bašić, Fowler and Pisanski state the general existence conjecture for nonprime orders \(m\ge9\) in Conjecture 24. Rozman and Šparl's Construction 6 (Construction 3.3 in arXiv v2) builds two layers from direct products of orbital graphs and joins the layers along a third orbital. Their Proposition 7 (v2 Proposition 3.4) gives the orbit criterion, and Theorem 10 (v2 Theorem 3.7) gives the spectral and valence conditions when the cross-layer orbital is diagonal. In §5 they explicitly suggest allowing more general nonsingular arc-transitive fibre graphs. [Bašić–Fowler–Pisanski, Conjecture 24](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i2p38/pdf#page=26) · [Rozman–Šparl, arXiv v2](https://arxiv.org/html/2508.17842v2) · [Journal version](https://doi.org/10.7151/dmgt.2634)

Here both base graphs are the odd cycle \(C_n\), the cross-layer orbital is diagonal, and the fibres are \(K_3\) and \(K_4\square K_4\). The fibre spectra are \(2,-1,-1\) and \(6,2^{[6]},(-2)^{[9]}\). The valence product is \((2\cdot2)(2\cdot6)=16\cdot3\). The odd cycle is connected and nonsingular. These facts give a direct specialization of Rozman–Šparl's Theorem 10 (v2 Theorem 3.7). The distinct total degrees, \(20\) and \(15\), preserve the layers under the full automorphism group. The manuscript and Lean proof give the kernel and orbit arguments directly.

## Coverage and historical priority

Table 5 lists 66 orders up to 150,000 left over after Corollaries 13–15 of Rozman–Šparl (v2 Corollaries 4.3–4.5). Filtering the journal table on p. 814 and the primary v2 table by divisibility by \(19\) gives exactly the fifteen orders in the manuscript and formal contract. This is coverage relative to those three corollaries. It leaves the broader conjecture open within the scope of this investigation. [Journal PDF, Table 5](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=2634#page=20) · [arXiv v2 Table 5](https://arxiv.org/html/2508.17842v2#S5.T5)

The particular choice of fibres and its \(19n\) family are the contribution isolated here. Exact-title, arXiv-ID, order, symmetry and rook-fibre searches did not identify a prior statement or proof of that specialization. The result follows from a published theorem through a short calculation in the direction explicitly suggested by its authors. Historical priority remains undetermined.

## AI and formal catalogue searches

A targeted Left to Solve check on 2026-12-01 returned HTTP 404 for its exact problem API key `arxiv-2508.17842`. Its broad nut-graph search was truncated and inconclusive. A GitHub search for open pull requests targeting `main` with that exact arXiv ID in the title returned zero results in the associated public agent repository. Supplemental indexed searches did not identify a matching Lean development. These searches have bounded coverage. [Left to Solve](https://lefttosolve.com/) · [GitHub search target](https://github.com/lefttosolve2/open-math-agents)

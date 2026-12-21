# Prior work and scope

Checked 21 December 2026. The [paper](paper/paper.pdf) uses journal numbering.

## The order question

- [Bašić, Fowler and Pisanski, *Vertex and edge orbits in nut graphs*](https://doi.org/10.37236/12619), Electronic Journal of Combinatorics 31(2) (2024), #P2.38, [Conjecture 24 on p. 26](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i2p38/pdf/#page=26), ask for a nut graph with two vertex and three edge orbits at every nonprime order at least nine. In the [preprint](https://arxiv.org/pdf/2312.03149#page=20) this is Conjecture 23. We address a list of odd orders and give parametric constructions. The conjecture is wider.
- [Bašić and Damnjanović, *Nut graphs with a prescribed number of vertex and edge orbits*](https://doi.org/10.1007/s10801-025-01492-6), Journal of Algebraic Combinatorics 63 (2026), article 9, vary the two orbit counts. Prescribing the order as well is an additional restriction.
- [Rozman and Šparl, *On nut graphs with two vertex and three edge orbits*](https://doi.org/10.7151/dmgt.2634), Discussiones Mathematicae Graph Theory 46 (2026), 795–817, give the valence condition in Lemma 4 (p. 800), the orbital construction in Construction 6 (p. 801) and the diagonal criterion in Theorem 10 (p. 804). The second [arXiv version](https://arxiv.org/abs/2508.17842v2) numbers the construction 3.3. Section 5 reports a computation with Corollaries 13–15. The 66 entries on p. 814 are exactly the list studied here. The [preprint table](https://arxiv.org/html/2508.17842v2#S5.T5) has the same orders.
- [Valiyaparampil, *Nut Graphs of Order 19n with Two Vertex Orbits and Three Edge Orbits*](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-19n-v1.0.5), Project Lemma 006, [Hexagon 2612.04558v1](https://hexagonmath.org/2612.04558v1), covers the 15 multiples of 19 on the list. Those six Lean modules are included unchanged in this source tree.

## Which arguments are being credited

The determinant condition on the two-by-two matrix of degrees within and between the orbits is the earlier valence test. Our point and pair theorem proves the exact singularity criterion for the specified labelled incidence construction, including even orders. It proves the entire nullspace formula, recovers all automorphisms and handles regular graphs whose two orbits induce isomorphic subgraphs. The count of opposite neighbourhoods obstructs an orbital presentation. A different tensor obstruction handles the graph of order 119,467.

**Figure 3 is prior work.** Rozman and Šparl already give a graph of order 35 outside Construction 6. Their Figure 3 on p. 815 is precisely the disjoint rule on five points with one label on the points and three colours on pairs. Page 5 of our paper explains how to read the labelling from their drawing. An [optional comparison](checks/README.md#comparison-with-the-journal) uses all 160 paths and all 1,225 adjacency entries. Their Figure 4 gives other examples outside that construction. We claim neither the first such example nor a classification.

**The 22 diagonal assignments are applications of earlier theory.** The earlier authors explicitly suggest varying the relations. Table 3 gives input factors and separates overlaps. Its first eight rows work for every odd cycle size at least three. The 27 entries in Table 2 and the two constructions in Sections 5 and 6 give 29 specific witnesses outside Construction 6, even up to isomorphism. The counts assign one method per order. They do not imply disjoint spectra for the methods.

All label graphs and classical geometries are ingredients. For comparison see [Lv and Wang on the q-Kneser spectrum](https://arxiv.org/abs/1105.2673), the [affine polar graphs](https://aeb.win.tue.nl/drg/graphs/VO.html), [orthogonal polar graphs](https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/classical_geometries.html), and the [136-vertex polar graph](https://www.math.mun.ca/distanceregular/graphs/no%2B5-4.html). Section 5 derives the parameters directly. Matching parameters alone would not identify a graph.

## Search and limits

Searches covered the authors, titles and citations, “nut graph”, “two vertex and three edge orbits”, “Conjecture 24”, “Table 5”, prescribed order, semiprimes, the orders 2839, 86683 and 119467 with and without separators, multiples of 17, point and pair incidence, orbital constructions and regular examples. Sources included journal and preprint versions, arXiv, indexed web and code results, and the public Hexagon catalogue. Hexagon title and abstract searches for nut graphs or the orbit counts found 006. The Left to Solve index did not provide a reliable match for the papers by identifier. Indexing is incomplete, and this search cannot establish absolute priority.

The verified order list is a literal transcription. The statement about the entire interval uses the computation of Rozman and Šparl for the other orders. This project does not repeat that computation, prove the conjecture in general or cover every odd multiple of 17 with cofactor at least three.

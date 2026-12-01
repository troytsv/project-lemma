# Priority review

Checked 2026-12-01 UTC. The two claims are \(\Delta(D_{2p^2})\ge 2p+1\) for every odd prime \(p\), where \(D_{2p^2}\) denotes a group of order \(2p^2\), and \(\Delta(D_{98})=15\).

## Difference bases in dihedral groups

Banakh and Gavrylkiv prove \(2\sqrt n\le\Delta(D_{2n})\) in Corollary 3 by counting the products of one rotation and one reflection. For \(n=p^2\) their stated inequality gives \(2p\). Their Proposition 7 gives an exact value for Singer parameters \(n=q^2+q+1\), which lie strictly between consecutive squares for \(q\ge 1\). Proposition 8 concerns even rotation order. Table 2 covers group orders through \(80\) and gives \(\Delta(D_{18})=7\), \(\Delta(D_{50})=11\), and \(\Delta(D_8)=4\). Thus \(p=3,5\) attain the bound in the paper and are already tabulated, while \(p=2\) is an excluded counterexample. [Published paper](https://doi.org/10.22108/ijgt.2017.21612) · [Author-hosted Table 2](https://gavrylkiv.cnu.edu.ua/wp-content/uploads/sites/188/2024/02/ijgt2019-1.pdf#page=5) · [arXiv v2](https://arxiv.org/abs/1704.02472v2)

## The equality obstruction

Equality in the reflection count gives two sets of size \(p\) whose sum parametrizes the rotation group bijectively. The conclusion that one of them is a coset of its subgroup of order \(p\) specializes Rédei's theorem on prime-cardinality factorizations of abelian groups, after translating the two factors to contain the identity. Corrádi and Szabó state the general theorem and give a shorter proof. The manuscript and Lean use a direct prime-square proof with the coefficients of \(\Phi_{p^2}\). [Rédei, 1965](https://doi.org/10.1007/BF01904843) · [Corrádi–Szabó, 1989, Theorem 1](https://doi.org/10.2140/pjm.1989.140.53)

Hoffman gives the telescoping obstruction in §5 of *Cyclic Affine Planes* (1952). He sums the differences between consecutive transversal representatives and compares with the sum of the residues congruent to \(1\). This already excludes the cyclic \((p,p,p,1)\) relative difference set needed in the equality case, and the obstruction holds there for composite orders greater than two as well. More generally, Pott's exponent bound excludes the \((p,p,p,1)\) parameters in \(C_{p^2}\) for odd \(p\). Schmidt states that bound as Result 3.3 in *Journal of Algebraic Combinatorics* 6(3) (1997), 279–297, DOI 10.1023/A:1008674331764. [Hoffman, pp. 300–301](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/084CED7EEF697A75FEC0D440159F2E33/S0008414X00036257a.pdf/div-class-title-cyclic-affine-planes-div.pdf#page=7) · [Pott, 1994](https://doi.org/10.1016/0097-3165(94)90020-5) · [Schmidt, Result 3.3](https://emis.de/ft/43511#page=5)

## Order 98 and historical priority

The case of order \(98\) lies beyond Banakh–Gavrylkiv's dihedral table. Their Table 1 and the OEIS sequence A283297 concern cyclic groups. Gavrylkiv's *Bases in Dihedral and Boolean Groups* studies products \(SS\) and its separate dihedral table also stops at \(80\). The exact \(D_{98}\) computation here uses quotients \(SS^{-1}\) and supplies an additional case beyond the published table. Targeted searches for the dihedral lower bound, the order \(98\) value, and the equivalent names \(D_{49}\) and \(Dih(49)\) did not identify a previous statement covering either claim. The classical ingredients are established, and the dihedral application follows by a short reduction. Historical priority remains undetermined. For larger primes the manuscript claims only the lower bound. [Cyclic sequence A283297](https://oeis.org/A283297/internal) · [Gavrylkiv's product-basis paper](https://cs.uwaterloo.ca/journals/JIS/VOL20/Gavrylkiv/gav4.html)

## AI and formal catalogue searches

A targeted Left to Solve check on 2026-12-01 UTC returned HTTP 404 for its exact problem API key arxiv-1704.02472. The broad related search was truncated and inconclusive. A GitHub search for open pull requests targeting main with that arXiv ID in the title returned zero results in the associated public agent repository. These checks have bounded coverage. [Left to Solve](https://lefttosolve.com/) · [GitHub search target](https://github.com/lefttosolve2/open-math-agents)

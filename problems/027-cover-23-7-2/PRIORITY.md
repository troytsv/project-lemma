# Earlier bounds for covering the pairs of 23 points

The question is whether 15 blocks of size seven can work. Allowing shorter blocks makes no difference because they can be enlarged. Equivalently, is the largest order for 15 blocks of capacity seven at least 23? Theorem 1 answers no.

## The two bounds before this calculation

- **Upper bound 16.** [Gordon, Kuperberg and Patashnik, Table 2 and key](https://arxiv.org/pdf/math/9502238v1#page=6) give 16 and credit a Todorov construction. The [journal article](https://doi.org/10.1002/jcd.3180030404) appeared in 1995. The table in [Gordon and Stinson, Table 1.33](https://dmgordon.org/papers/hcd.pdf#page=4) marks the values on 22 and 24 points as exact and gives 16 on 23 points without that mark. The actual lists in [Table 1 of this paper](paper/paper.pdf#page=2) come from [Daniel Gordon’s archived repository](https://doi.org/10.5281/zenodo.24119701). The proof does not require identifying their original construction method.
- **Lower bound 15.** In [Horsley, Theorem 1](https://arxiv.org/pdf/1409.0485v3#page=2), take $v=23$, $k=7$ and $\lambda=1$. Then $22=4\cdot6-2$, so $r=4$ and $d=2<r-\lambda=3$. The bound is $\lceil 23\cdot5/8\rceil=15$. The result here raises that lower bound by one.

[Gordon’s repository page](https://dmgordon.org/covering-designs/) points to the [Covering Repository](https://www.coveringrepository.com/systems.aspx?k=7&m=2&t=2). On 21 December 2026 its row for 23 points, $k=7$ and $t=m=2$ still listed 16 blocks and a lower bound of 15. The adjacent rows gave 13 for 22 points and 17 for 24.

## Related exact results

[Gippini Requeijo, Theorem 1](https://arxiv.org/pdf/2610.31696v1#page=2) uses the blocks through one minimum-degree point to settle other parameters. This proof uses all points of minimum degree together. The two extra meetings available at each such point limit the number of possible incidence patterns.

For the inverse question, [Paper 018, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.4) gives $N_{14}(7)=22$. The bound in [Paper 022, Theorem 1](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-coverings-v1.0.4) gives $N_{15}(7)\le\lfloor 27\cdot7/8\rfloor=23$. Its exact formula is proved for capacities at least 27. The new exclusion at seven gives $N_{15}(7)=22$ independently of both results.

A search through 21 December 2026, including [recent covering updates](https://dmgordon.org/AI_Results/) and the [Hexagon preprints](https://hexagonmath.org/), located no earlier exclusion for these parameters.

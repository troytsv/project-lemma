# Fifteen blocks and earlier work

Literature and design records reviewed on 12 December 2026.

## The ratio was already attainable

On 16 March 2011 Jan de Heer and Steve Muir recorded a cover of every pair of 81 points by fifteen blocks of size 24. This gives the ratio $81/24=27/8$. Replacing each point by the same number of copies preserves that ratio. Together with the [fourteen-block ceiling](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0), the example already implies $C(81,24,2)=15$.

The question here is how many points **any** fifteen blocks of capacity $k$ can cover in pairs. The paper proves the upper bound $27k/8$, characterizes equality and gives the exact integer maximum for $k\ge27$. At capacity 27, for example, rounding the bound down permits 91 points, but only 90 fit. The [fourteen-block result](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.0) supplies the lower transition in the interval for fourteen, fifteen and sixteen blocks.

De Heer and Muir also recorded a cover of 55 points by sixteen blocks of size 16 on 1 May 2010. Replication gives $C(55q,16q,2)\le16$ for every positive integer $q$. The fifteen-block bound gives the reverse inequality since $8\cdot55>27\cdot16$. For other capacities the paper retains fourteen of the 23 membership patterns, redistributes the 55 points and supplies separate remainder rows. The largest order constructed this way may fall short of the true sixteen-block maximum.

Both designs come from Daniel M. Gordon’s [La Jolla Coverings Repository, version 1.2.1](https://doi.org/10.5281/zenodo.24119701), dated 10 November 2026, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper regroups the 2011 design by membership pattern. Checks on the archived blocks covered all 3,240 pairs in that design and all 1,485 in the 2010 design.

## Fractional matching and graph colouring

For pairwise intersecting nonempty subsets of fifteen labels, with nonnegative real weights summing to at most one at each label, the maximum total weight is $27/8$. [Guiduli and Király](https://people.cs.uchicago.edu/~laci/students/guiduli.dir/barry-kiraly.pdf#page=4) distinguish two Mills numbers. The reciprocal $8/27$ gives the first Mills number and the all-to-all comparison data limit by [Hall, Horsley and Stinson, Lemmas 3.1(b) and 3.4](https://arxiv.org/html/2309.00213#S3).

[Boyadzhiyska, Lang, Lo and Molloy](https://arxiv.org/pdf/2411.04071#page=5) use this fractional maximum in Definition 2.5. Their Observation 2.2 and Lemmas 2.6–2.7 give the profile description of stars and bounds via merging and rounding. Here, merging colours in a minimum colouring gives an integer pair cover. This yields the exact worst minimum palette for fifteen stars sharing a centre, each of degree at most $k$, for $k\ge27$. For fifteen general graphs the asymptotic value $(27/8)\Delta+o(\Delta)$ as the degree bound $\Delta$ grows follows by [their Theorem 1.1](https://arxiv.org/pdf/2411.04071#page=2).

## Limits of the comparison

The review covered small fixed numbers of blocks, inverse pair and clique coverings, fractional matching, Mills numbers, data limits and simultaneous edge colouring. It found no earlier proof of the universal fifteen-label bound or the full integer formula in the sources examined. Some [older sources](https://github.com/troytsv/project-lemma/blob/mills-14-v1.0.0/problems/001-mills-number-14/l14/prior-work.md) and the [successor database’s entry history](https://www.coveringrepository.com/history.aspx?id=110643) could not be checked. Historical priority remains uncertain.

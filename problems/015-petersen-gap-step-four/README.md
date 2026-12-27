# Problem 015 · The gap-vertex number at inner step four

The gap at a vertex is the largest label among its neighbors minus the smallest. Adjacent vertices must have different gaps. For $0<2k<n$, the generalized Petersen graph $P(n,k)$ has $2n$ vertices, $n$ in each layer. Every $P(n,4)$ with $n\ge9$ has gap-vertex number three. For every such $n$ outside $\{9,12,17\}$, the outer cycle can receive the minimum label throughout. The proof builds the inner labels from the strings `01012` and `012`. A cyclic window lemma extends five base words to arbitrarily large values of $n$.

This settles the inner-step-four case of Sundarrajan and Murugan’s Conjecture 4.1. See the [full classification in Problem 016](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-conjecture-v1.0.1) for all other inner steps.

[Version 1.0.6 release](https://github.com/troytsv/project-lemma/releases/tag/petersen-gap-step-four-v1.0.6) (28 December 2026) · [Paper](paper/paper.pdf) · [Independent checker](checks/check_words.py) · [Lean verification](formal/VERIFICATION.md) · [Prior work](solution/PRIORITY.md) · [Publication record](PUBLICATION.md) · [Citation](CITATION.cff)

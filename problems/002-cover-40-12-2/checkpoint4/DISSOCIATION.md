# Distinct subset sums in every fifteen-block cover

Assume the [two-pattern exclusion](MARKED-SUPPORTS.md) and the earlier upper bound of two on the multiplicity of any four-type. Among all distinct rank-four incidence vectors of any hypothetical cover, no two different subsets can have the same sum in the integers. This property is called dissociation. [Lev and Yuster, On the size of dissociated bases](https://arxiv.org/abs/1005.0155)

**Proof.** Cancel common rows in a putative equality. The remaining nonempty sides have the same size because every row has four entries equal to one. Each side has size at least two because the types are distinct. Remove one physical copy from every type on one side and add one to every type on the other. All block sizes and all pair-covering requirements are preserved. If an already doubled type participates, choose its side as recipient, giving a forbidden triple. Otherwise all recipient types become doubled, giving at least two doubled types in the new cover. Both conclusions are impossible.

This also settles the quantifier in the [forest argument](EXCHANGES.md). A cycle would exhibit an equal-sum relation. Hence the forest restrictions hold in **every** cover, without choosing one that maximizes duplication. The population and multiplicity table therefore leaves only seven possibilities for (number of rank-four points, number of doubled types): (20,0), (20,1), (21,0), (21,1), (22,0), (22,1), (23,1).

## A forced pivot among sixteen distinct types

In every sixteen distinct rank-four types, some singleton has total intersection excess at least four with the other fifteen. For types u,v their excess is the number of common coordinates minus one. A doubled type has at most two units available for all other physical points, so it cannot be the pivot.

**Proof.** For the chosen rows let M be their incidence matrix. Put H=MMᵀ−J=M(I−J/16)Mᵀ. The all-ones matrix in the middle has order fifteen, so I−J/16 is positive definite. Consequently ker H=ker Mᵀ. The diagonal of H is three and its off-diagonal entries wᵢⱼ are nonnegative excesses. If every weighted degree sᵢ is at most three, its quadratic form is

    zᵀHz = Σᵢ (3−sᵢ)zᵢ² + Σᵢ<ⱼ wᵢⱼ(zᵢ+zⱼ)².

Sixteen rows on fifteen coordinates force a nonzero kernel vector. On its nonzero support every vertex has degree three, and adjacent coordinates have opposite values. On any connected component of that support the vector can therefore be replaced by alternating +1 and −1, zero elsewhere. This new vector is in ker H and hence ker Mᵀ, contradicting dissociation. This specializes the signless-Laplacian kernel argument already used at the preceding checkpoint. [Earlier twenty-type lemma](../checkpoint3/LOW-EXCESS.md) · [Cvetković, Rowlinson and Simić](https://www.sciencedirect.com/science/article/pii/S0024379507000316)

In particular at least m−15 distinct singletons can be removed successively, each spending at least four of its five excess units on *still-present* rows, where m is the number of distinct rank-four types. This gives at least four such pivots even in the smallest remaining case m=19. A degree-three bipartite component of any induced excess graph with all its internal weighted degrees three likewise yields an immediate forbidden exchange, regardless of its external neighbors. These restrictions can prune a construction search as soon as the indicated rows occur. No residual case is excluded by the pivot statement alone.

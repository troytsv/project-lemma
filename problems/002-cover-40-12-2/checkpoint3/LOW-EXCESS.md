# A restriction on twenty distinct rank-four types

In a fifteen-block covering, select twenty distinct rank-four types, taking one point of each. For two selected points put w(i,j)=|T_i∩T_j|−1 and w(i,i)=0. **Some selected point has total excess at least four within the selection.** This conclusion needs no assumption about the other twenty points. In the case of twenty rank-four points and zero doubles, some four-block pivot spends at least four of its five surplus units on other rank-four points. Its twenty rank-five partners collectively have at most one excess incidence with it.

The starting point is the excess-matrix rank method from Horsley's Lemma 6. The quadratic-form decomposition into nonnegative edge terms and the role of bipartite components also occur in the [Lean covering project's kernel argument](https://raw.githubusercontent.com/jamesyc/covering/main/paper/c24-14-4.tex). The following specialization and final column-rank test establish the stated restriction. [Horsley, §2](https://arxiv.org/pdf/1409.0485)

Let M be the 20 by 15 binary membership matrix and W the matrix of the w(i,j). Then MMᵀ=J+3I+W. Suppose every weighted degree s_i is at most three. The quadratic form of 3I+W is

    Σ_i (3−s_i)z_i² + Σ_{i<j} w(i,j)(z_i+z_j)².

It is nonnegative. A connected component of positive-weight edges contributes a kernel dimension exactly when every vertex has weighted degree three and the component is bipartite. In that case a kernel vector alternates signs across its two parts and the dimension is one. Since the types are distinct, every weight is at most two. A qualifying component must therefore have at least two distinct neighbors per vertex and at least four vertices. The kernel has dimension at most five. Adding the positive semidefinite J cannot increase this dimension. Since M has fifteen columns, MMᵀ has rank at most fifteen. Equality is forced everywhere: M has column rank fifteen and all twenty vertices belong to five qualifying four-vertex components. In particular every induced weighted degree is exactly three.

Now MMᵀ times the all-ones vector equals 26 times that vector, whereas M times the all-ones vector equals four times the all-ones vector. Thus

    M(4 Mᵀ 1 − 26·1) = 0.

Full column rank forces every column sum of M to equal 26/4, which is impossible for integer column sums. This proves the assertion.

The earlier [Gram moment example](../checkpoint2/low-count/GRAM-BOUND.md) has weighted degree three at every low vertex. It passed scalar moment tests; this rank argument excludes the entire indicated graph class. The proof uses a known matrix method and does not establish historical priority for the specialization. [Finite boundary examples](check_excess.py)

# Regular Nut Graphs of Odd Order with Two Vertex Orbits and Three Edge Orbits

[Paper](paper/paper.pdf) · [Precise statements](Statement.lean) · [Reproduction guide](checks/README.md) · [Prior work](PRIORITY.md) · [Verification](PUBLICATION.md)

**How few neighbours can each vertex have if all vertices have the same degree?** Require a nut graph with two vertex orbits and three orbits of undirected edges under all its symmetries. The nut condition means there is a way to put a nonzero real weight on every vertex so the weights of its neighbours sum to zero. Every solution of those equations must be a multiple of that one.

For almost every odd number $n$ of vertices the answer is **twice the least prime factor of $n$**. More generally, fix a degree bound in advance. For almost every odd $n$, the degrees up to that bound that occur are exactly the positive even numbers sharing a prime factor with $n$. The fraction of exceptions among the first $X$ odd numbers tends to zero. For each fixed positive even degree $d$, the limiting proportion admitting that degree is $1-2\varphi(d)/d$.

The small degrees have an exact answer. Through degree eight only degree six can occur, at precisely the orders $3uv$ with $u,v$ odd and at least three. Order 27 works. Order 33 passes the common-factor test but fails because 11 is prime.

## Three graphs of degree 34 on 1,445 vertices

In Example 5, the edges on the right form seventeen pentagons. Each left vertex has two right neighbours on one pentagon. Their distance measures one construction parameter. A second distance, between the midpoints of two such pairs, measures the other. The three successful choices give the distance pairs $(1,2)$, $(2,1)$ and $(1,1)$. Even a change of all vertex names leaves them distinguishable.

The paper counts the successful choices exactly within each construction for fixed auxiliary data. This gives a lower bound on the total number of isomorphism classes. For every fixed $f(n)=o(n^2)$ taking positive integer values, almost every odd order has at least $f(n)$ examples at the least degree and at each admissible degree up to any fixed cutoff.

Among odd multiples of seventeen, degree 34 is available with limiting proportion one and is least with limiting proportion $384/1001$. Here the cofactor ranges over all odd integers. The results do not decide existence at every individual order $17p$ with $p$ prime. Conjecture 24 of Bašić, Fowler and Pisanski also allows unequal degrees. [Paper 032](https://github.com/troytsv/project-lemma/releases/tag/nut-graphs-order-17n-v1.0.0) treats the smallest possible maximum degree with a partition condition or a large-prime threshold.

Run `python3 -B checks/verify.py` from this directory for the graph and arithmetic checks. The [guide](checks/README.md) covers the separate Lean replay and PDF checks.

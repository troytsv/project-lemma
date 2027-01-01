# The multiplier three question

For a binary subspace, covering means that the union of its cyclic shifts contains every binary word of the given length. Denote the largest codimension of such a subspace by $h_2(n)$.

## The starting point

Aaronson, Groenland and Johnston, [Cyclically covering subspaces in 𝔽₂ⁿ](https://arxiv.org/abs/1903.10613v3), *Journal of Combinatorial Theory, Series A* **181** (2021), 105436, give the values at $3,6,12,24$ in Table 1. Their [discussion just before Problem 7.3](https://arxiv.org/pdf/1903.10613v3#page=34) asks when this sequence next increases and whether it diverges. Their Theorem 2.1 already propagates the lower bound three from twelve to every multiple of twelve.

## What changes at large lengths?

At 48, counting the words in 48 translates bounds the codimension by five. The inequality $h_2(2n)\le 2h_2(n)$ gives six from the known value at 24. See also the algebraic proof in Li and Yuan, [Cyclic codes and cyclically covering subspaces over finite fields, Theorem 5.3](https://arxiv.org/pdf/2607.02239v1#page=32). Wang and Shi, [Cyclic codes and cyclically covering subspaces, Theorem 5](https://arxiv.org/pdf/2607.24351v2#page=6), study lengths $2p$ with $p\ge5$ prime and 2 a primitive root. These lengths lie outside the present family. Neither preprint is needed in our proof.

[Theorem 1](paper/paper.pdf#page=1) gives three at 48 and every later doubling. Its upper bound comes from the incompatibility of two different last indices with the same zero residue. The proof also constructs a subspace and chooses a shift for each word. It establishes that three occurs infinitely often in Problem 7.1 and gives a negative answer to divergence for multiplier three in Problem 7.3. The general questions remain outside its scope.

These comparisons identify the specific question and bounds used for context. They make no claim of historical priority.

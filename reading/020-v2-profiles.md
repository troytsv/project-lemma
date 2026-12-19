# Checking the one-overlap count one profile at a time

[Problem 020, version 2.0.4, pp. 4–7](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.4/dihedral-two-coset-obstruction-v2.0.4.pdf#page=4) separates two demands on a dihedral difference basis. Mixed pairs must supply every reflection. Pairs from the same component must supply every rotation. Satisfying the first can still leave rotations missing.

## Why the example at seven fails

Take $A=\{-2,-1,0,1,2\}$ and $B=\{2+5k:0\le k\le9\}$ modulo 49. The mixed sums give the integers 0 through 49 once each. After reduction only zero occurs twice. The two sets are symmetric, so internal sums and differences give the same targets.

In residue zero modulo seven, the ordered internal sums give 0 fifteen times, 14 three times and 35 three times. There are three diagonal pairs. The number of unordered pairs available **away from the physical zero** is therefore

$$
\frac{21+3}{2}-\frac{15+1}{2}=12-8=4.
$$

Only $(0,0)$ is diagonal among the fifteen sums equal to zero. Six other multiples of seven need a pair each. The four available pairs cannot suffice.

## A direct check of Table 3

After centering as on p. 4, let $\alpha,\beta$ count elements in each residue class modulo $p$. The component sizes satisfy $a+b=2p+1$ and $ab=p^2+1$, with $a<b$. Use cyclic convolution $(u*v)_j=\sum_i u_i v_{j-i}$, indices modulo $p$. Set $h=(p-1)/2$, $L=p+1$, $M=L^p-1$ and $E(u)=\sum_{i=0}^{p-1}u_iL^i$.

The mixed equation (4) implies $E(\alpha)E(\beta)\equiv1\pmod M$ because the constant profile with value $p$ evaluates to $M$. Digits lie between 0 and $p$, and $\beta$ has mass below $p^2$, so $E(\beta)<M$. Inversion gives the only candidate. For example, at seven the words are 294985 and 332426, whose product is 1 modulo 2097151.

~~~text
For each nonnegative h-tuple u with sum at most floor(a/2):
    α = (a − 2 sum(u), u, reverse(u))
    Count one first profile.
    Skip if E(α) has no inverse modulo M.
    Decode its least nonnegative inverse in exactly p base-L digits,
        least significant first, padding with zeros. Call this β.
    Require β[i] = β[−i] and sum(β) = b.
    Require (α * β)[j] = p + [j = 0] for every j. Count one mixed pair.
    R = α * α + β * β
    Require R[j] ≥ p + (a+b−1)[j = 0] for every j. Count one ordered survivor.
    Require R[2i] + α[i] + β[i] ≥ 2p(1 + [i = 0]) for every i.
    Count one parity survivor.
~~~

Brackets mean 1 when true and 0 otherwise. The mixed equality guards against carries. For the ordered test, symmetry gives exactly $a+b$ ordered pairs summing to the physical zero, one for each choice of first entry within its component. Thus $R[0]-(a+b)$ must cover the other $p-1$ targets in that fibre. Every other fibre needs at least $p$ pairs. The last test is (5) with $j=2i$, which visits every residue because $p$ is odd. A survivor would leave this exclusion test inconclusive.

| $p$ | First profiles | Mixed | Ordered | Parity |
|---|---:|---:|---:|---:|
| 3 | 2 | 1 | 1 | 1 |
| 7 | 10 | 3 | 3 | 0 |
| 13 | 462 | 39 | 30 | 0 |

Direct pairing reproduces the first two rows and single-word inversion reproduces the third. At 31, distributing thirteen pairs among fifteen off-centre positions and the centre gives $\binom{28}{13}=37{,}442{,}160$. The proof may put a largest off-centre count $m$ first by dilation. For each $0\le m\le13$, count fourteen entries between 0 and $m$ of sum at most $13-m$. Summing gives 3,703,964 normalized profiles, including ties. Only those two domain sizes were recomputed here. The complete exclusion at 31 uses the paper’s certified computation across 64 modules on p. 7.

OpenAI Codex prepared this conventional explanation and its numerical checks. It adds no Lean theorem or human review.

Earlier editions · [Problem 020, version 2.0.3, pp. 4–6](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.3/dihedral-two-coset-obstruction-v2.0.3.pdf#page=4) · [Problem 020, version 2.0.2, pp. 4–6](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.2/dihedral-two-coset-obstruction-v2.0.2.pdf#page=4) · [Problem 020, version 2.0.1, pp. 4–6](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.1/dihedral-two-coset-obstruction-v2.0.1.pdf#page=4) · [Problem 020, version 2.0.0, pp. 4–6](https://github.com/troytsv/project-lemma/releases/download/dihedral-two-coset-obstruction-v2.0.0/dihedral-two-coset-obstruction-v2.0.0.pdf#page=4)

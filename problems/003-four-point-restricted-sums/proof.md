# Four-point restricted sumsets at the top of the band

Let $p$ be prime and $A,B\subseteq\mathbb F_p$, with $k=|A|\ge7$ and $|B|=4$. Write $A\mathbin{\widehat{+}}B$ for the sums $a+b$ with $a\in A$, $b\in B$ and $a\ne b$. If $k+8\le p+1$ and $|A\mathbin{\widehat{+}}B|=k+2$, then $|A+B|\ne p-1$. This excludes the $|B|=4$ case of the top of the band in Li, Long and Liang's Conjecture 4.1. Their Theorem 4.9 excludes the corresponding $|B|=3$ case. [Li, Long and Liang, version 4, §4.2](https://arxiv.org/abs/2609.10148v4)

Zhang and Li’s earlier classification also implies the endpoint exclusion. The argument below gives an independent proof and a sharp bound on the number of reflections. [Prior-work comparison](solution/PRIORITY.md)

## Reduction to four points

Suppose $|A+B|=p-1$. The difference $D=(A+B)\setminus(A\mathbin{\widehat{+}}B)$ consists of diagonal sums from $A\cap B$, so $|D|\le|A\cap B|\le4$. On the other hand, $k+8\le p+1$ gives $|D|=p-1-(k+2)\ge4$. Equality throughout gives $B\subseteq A$, $D=\{2b:b\in B\}$ and $|\mathbb F_p\setminus A|=7$.

Put $R(B)=\{2b-c:b,c\in B,\ b\ne c\}$. If $2b-c\in A$, then $(2b-c)+c=2b\in D$ would have an unequal-summand representation. The two summands differ because $b\ne c$ and $p\ge17$, the latter following from $p\ge14$ and primality. Thus $R(B)\subseteq\mathbb F_p\setminus A$, giving $B\cap R(B)=\varnothing$ and $|R(B)|\le7$.

## Four-point reflection bound

For every prime $p\ge17$, a four-element $B\subseteq\mathbb F_p$ with $B\cap R(B)=\varnothing$ has $|R(B)|\ge8$. Suppose otherwise. Two of the twelve ordered-pair expressions coincide, say $2a-b=2c-d$, with $a\ne b$, $c\ne d$ and $(a,b)\ne(c,d)$. Then $a\ne c$ and $b\ne d$. The only possible identifications are $b=c$ and $d=a$. If both hold, $3(a-c)=0$, which is impossible.

- If $b=c$, then $d=3c-2a$ and the affine map sending $a,c$ to $0,1$ sends $d$ to $3$. If $d=a$, interchange the two ordered pairs to obtain the same form. Thus, up to an affine map, $B=\{0,1,3,x\}$.
- If all four points differ, send $c,a$ to $0,1$ and write $x$ for the image of $d$. The relation $b-d=2(a-c)$ gives $B=\{0,1,x,x+2\}$.

An affine map $f(z)=uz+v$, $u\ne0$, commutes with the reflection operation, since $f(2a-b)=2f(a)-f(b)$. For the first template choose the eight forms

$$
-x,\quad 2-x,\quad 6-x,\quad -3,\quad -1,\quad 2,\quad 5,\quad 6.
$$

For the second choose

$$
-x-2,\quad -x,\quad 2-x,\quad -1,\quad 2,\quad x-2,\quad x+4,\quad 2x-1.
$$

Each list consists of reflections of distinct positions in its template. If $|R(B)|\le7$, some pair of forms agrees. Pairs of equal slope have different intercepts with absolute difference at most $9$, so cannot agree modulo $p$. Each other pair pins $x$ to a rational $n/d$, reduced modulo $p$, with $1\le d\le3$.

For each such rational, multiply the four-point template by $d$ and compute the integer reflection set. A repeated point or an intersection with the reflection set over the integers persists modulo every prime, so discard that template. For the remaining templates, the following table lists the integer reflection count at each rational parameter.

| Template | Rational parameters from collisions | Admissible parameters and reflection counts |
|---|---:|---|
| $\{0,1,3,x\}$ | 12 | $-6\mapsto10$, $-5\mapsto10$, $-4\mapsto10$, $-2\mapsto10$, $4\mapsto9$, $7\mapsto10$, $9\mapsto10$ |
| $\{0,1,x,x+2\}$ | 14 | $-5\mapsto9$, $-1/3\mapsto9$, $1/3\mapsto10$, $3/2\mapsto10$, $4\mapsto9$, $5\mapsto10$ |

The integer reflection count can drop modulo $p$ only if $p$ divides the nonzero difference of two integer reflections. The next table lists every such prime $p\ge17$ for each admissible rational parameter and gives the modular reflection count. The value $d$ stays invertible in each field, so scaling back does not change cardinalities.

| Template | Parameter | Prime and modular reflection count |
|---|---:|---|
| First | $-6$ | $17\mapsto8$, $19\mapsto9$, $23\mapsto9$ |
| First | $-5$ | $17\mapsto8$, $19\mapsto9$ |
| First | $-4$ | $17\mapsto9$, $19\mapsto9$ |
| First | $7$ | $17\mapsto9$, $19\mapsto9$ |
| First | $9$ | $19\mapsto9$ |
| Second | $-5$ | $17\mapsto8$ |
| Second | $-1/3$ | $17\mapsto8$ |
| Second | $1/3$ | $17\mapsto9$, $19\mapsto9$ |
| Second | $3/2$ | $17\mapsto9$, $19\mapsto9$ |
| Second | $4$ | $17\mapsto8$ |
| Second | $5$ | $17\mapsto8$, $19\mapsto9$ |

Thus none of the rational templates can produce a four-point counterexample in any prime field with $p\ge17$. The reflection bound contradicts the complement bound above.

Run `python check_reflections.py` from this directory to calculate both tables using exact arithmetic. The checker generates the eight forms from the templates, solves their pairwise equations, and factors the differences. Its certificate covers 26 rational parameters and 19 modular exceptions. The affine reduction and the argument for the completeness of the prime checks are given above.

# Reconstructing the five cases in the deletion proof

[Problem 019, version 2.0.6, pp. 5–6](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.6/six-point-reflections-v2.0.6.pdf#page=5) asks whether six progression-free points with at most 27 reflections can leave more than 21 after **every** deletion. Page 5 shows that a failure must have exactly 27 outputs, exactly 22 after each deletion, and four distinct indices in every collision. This rules out primes below 29.

Page 6 derives five forms by translating and scaling the labels. For integer inputs the normalized coordinates may be rational. Here is one way to finish Theorem 3 using all possible collision lines. The Lean proof uses a separate selection of 665 ordered lists. Here we reproduce the revised paper’s counts by sorting the labels and counting each resulting list once per form.

## A worked intersection

Take form D, $(0,1,4,x,x+2,y)$. Two possible collisions are

$$
2\cdot0-1=2\cdot4-y,\qquad 2x-(x+2)=2y-0.
$$

The equations have coefficient rows $(9,0,-1)$ and $(2,-1,2)$ in the order $1,x,y$. Their cross product is $(-1,-20,-9)$. Negate the entire triple to make its first coordinate positive. Now $(D,X,Y)=(1,20,9)$, so $x=X/D=20$ and $y=Y/D=9$. Reversing the lines gives the same normalized triple. The six labels have 30 integer reflections. Modulo 47 they are progression-free and have exactly 27, but their deletion scores in the displayed order are $21,21,21,21,22,22$. This is why we test the deletions even after finding score 27.

## The same rule for all five forms

Start each list with $0,1$. Append the four entries below. The last columns give independently reproducible counts for this procedure.

| Form | Append | Lines kept | Sorted models | Largest width |
|---|---|---:|---:|---:|
| A | $x,x+1,y,y+2$ | 27 | 22 | 23 |
| B | $x,x+2,y,y+2$ | 28 | 59 | 27 |
| C | $x,x+2,y,y+4$ | 65 | 526 | 46 |
| D | $4,x,x+2,y$ | 65 | 486 | 42 |
| E | $-4,x,x+2,y$ | 74 | 630 | 50 |

Write each label as a coefficient row $P_i$ in the order $1,x,y$. Keep the indices on all 36 cells $f_{ij}=2P_i-P_j$. To **screen** a table, compare every two different cells $(i,j)$ and $(k,l)$ with equal values. Reject unless $i,j,k,l$ are four distinct indices. In particular, a diagonal cell cannot agree with any other cell. Also reject fewer than 27 distinct values overall or fewer than 22 after erasing any one row and its matching column. These failures persist under further identifications.

~~~text
For each form:
    Test every x,y directly modulo 29, 31, 37 and 41.
    Form all nonconstant differences r of outputs on four distinct indices.
    Divide by the gcd and make the first nonzero coefficient positive.
    Deduplicate r. Keep it if the table of f_ij × r passes the screen.
    For each unordered pair of kept lines r,s:
        Put (D,X,Y) = r × s. Check |D| < 29 and 1 ≤ gcd(D,X,Y) ≤ 41.
        Skip D = 0 only after those checks.
        If D < 0, negate all three coordinates so the order of r,s is immaterial.
        Evaluate each P_i by dot product with (D,X,Y).
        Skip repeated labels. Screen their 36 integer reflections.
        Subtract the minimum label, divide by the gcd, sort and deduplicate.
    For each surviving list of width w, test it over the integers
    and modulo every prime from 43 through 3w.
~~~

A direct test asks for six distinct progression-free labels, score 27 and all six deletion scores 22. No list passes.

**Why two lines suffice.** Each form starts with more than 27 distinct coefficient rows, so two different rows must agree at the proposed solution. In a difference of rows, the constant term has magnitude at most 24 and the other coefficients have magnitude at most 3. A nonzero constant cannot vanish here, and dividing by the gcd is safe. The collision thus gives a line $r$.

On that line, equal cross products $f_{ij}\times r=f_{kl}\times r$ force the two values to agree. The row difference is parallel to $r$, and the coefficients of $r$ have gcd 1, so the difference is an integer multiple of $r$. Thus grouping by cross product gives upper bounds on the seven counts. Check for each kept line that at least one count still exceeds its target. A failure would force a collision between different groups of that table, hence a second distinct line. Both lines must pass the screen because their forced equalities hold at the proposed solution.

**Why reduction is safe.** Parallel lines can coincide at a small prime. In E, the rows $(10,-1,0)$ and $(11,3,0)$ have cross product $(0,0,41)$. Both equations hold at $x=10$ modulo 41. This prime is covered by direct testing.

For primes at least 43 the gcd check ensures that the cross product stays nonzero. Every common solution vector $(1,x,y)$ must be proportional to it. When $D=0$ this is impossible. Otherwise $0<|D|<29$, so the integer labels obtained by dot product are the normalized labels scaled by an invertible $D$. They include $0,D$, so the gcd after translation divides $D$. Translation and division by that gcd preserve scores and deletions. The same argument works over the rationals. For a sorted list of width $w$, all reflections lie in $[-w,2w]$. Beyond $3w$, reduction preserves every equality and inequality of values relevant to the test.

This conventional check concerns Theorem 3. Theorem 1 on pp. 2–4 separately uses the 144 five-point lists from reference [3]. Readers can try all 144 in place of the 72 representatives, but still need that catalogue and the smaller-prime checks. OpenAI Codex prepared and tested this explanation. It adds no Lean theorem or human review.

Earlier editions · [Problem 019, version 2.0.5, pp. 5–6](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.5/six-point-reflections-v2.0.5.pdf#page=5) · [Problem 019, version 2.0.4, pp. 5–6](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.4/six-point-reflections-v2.0.4.pdf#page=5) · [Problem 019, version 2.0.3, pp. 5–6](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.3/six-point-reflections-v2.0.3.pdf#page=5) · [Problem 019, version 2.0.2, pp. 5–6](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.2/six-point-reflections-v2.0.2.pdf#page=5) · [Problem 019, version 2.0.1, pp. 5–6](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.1/six-point-reflections-v2.0.1.pdf#page=5) · [Problem 019, version 2.0.0, pp. 5–6](https://github.com/troytsv/project-lemma/releases/download/six-point-reflections-v2.0.0/six-point-reflections-v2.0.0.pdf#page=5)

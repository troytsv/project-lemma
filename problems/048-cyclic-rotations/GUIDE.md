# One turn of the circle

Write 110000 around a circle. Number the positions $0,1,\ldots,5$ and start at $s$. Add the bits there and two places ahead, modulo two, to get $c_s$. The first test passes at positions 2 and 3.

For the second test add the readings at opposite positions. It passes at positions 1 and 4. Both tests can pass individually, yet no turn makes them pass together.

| Start $s$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $c_s$ | 1 | 1 | 0 | 0 | 1 | 1 |
| $c_s+c_{s+3}$ | 1 | 0 | 1 | 1 | 0 | 1 |
| $c_{s+2}+c_{s+5}$ | 1 | 1 | 0 | 1 | 1 | 0 |

Move the second test by two places. The first and last rows now share a zero at 2. Why does this change work for every word of length six?

Write $d_s=c_s+c_{s+3}$. The three values $d_0,d_1,d_2$ sum to zero because every bit occurs twice. If all three are zero, use any zero of $c_s$. There is one since $c_0+c_2+c_4=0$. Otherwise just one of the three is zero. Pick $s$ with $d_{s+2}=0$. Then $d_s=1$, so exactly one of $c_s,c_{s+3}$ is zero. The moved test passes at both starts since $d$ repeats after three places. Take the start where the first test also passes.

## What happens when the length doubles?

At twelve the construction gives three independent tests. In [Table 2](paper/paper.pdf#page=3) we choose a residue and then two bits to clear the checks, starting with the last. This works through every further doubling.

Why can we never add a fourth? Compare a check with a copy displaced by three places and add them. Repeat until the next comparison vanishes. At the last nonzero stage the readings on shifted unit vectors repeat every three positions and have exactly one zero per period. Two checks reaching their last stage at different times cannot put that zero in the same place. [Lemma 3](paper/paper.pdf#page=2) constructs a word that would defeat such a pair. The argument then embeds the whole space of checks into at most three binary coordinates.

[Paper](paper/paper.pdf) · [Earlier results](PRIORITY.md) · [Small examples to run](verification/README.md) · [What Lean checks](PUBLICATION.md)

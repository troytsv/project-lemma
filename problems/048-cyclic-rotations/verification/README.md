# Small rotation checks

Run from the directory containing [Statement.lean](../Statement.lean).

~~~sh
python3 -I -B -X utf8 verification/examples.py
~~~

[examples.py](examples.py) uses only the Python standard library. Bit $i$ is coordinate $i$, starting at zero. A mask $b$ reads the parity of the positions common to $b$ and the word. Its zero set is a hyperplane when $b\ne0$. The program forms the common kernel of the listed masks and takes the union of all its cyclic rotations.

| Length | Masks in decimal | Kernel size | Words to cover |
| ---: | --- | ---: | ---: |
| 3 | 3 | 4 | 8 |
| 6 | 5, 54 | 16 | 64 |
| 12 | 153, 1300, 2925 | 512 | 4096 |

The masks are also computed from $x_0+x_M$ at length $3M$. Each difference replaces a mask by its exclusive-or with its rotation by three. The program shifts the final $\min(M,3)$ nonzero levels by successive multiples of $M$. For every nonzero check in their span, it reads the last level and records its height and zero phase. At length 48 it checks independence, phases and 51 sample words only.

**Why the offsets matter.** At length six, word 3 has ones at 0 and 1. Shift 2 recovers a kernel word for the listed checks. Replacing 54 by 45 keeps rank two but loses every shift of word 3. At length twelve the corresponding change from 2925 to 1755 keeps rank three and loses word 67, supported at 0, 1 and 6. The original checks accept it at shift 6. Both changes repeat a phase at different heights.

**Why the quantifiers matter.** At lengths three and twelve the two constant words realize either bit separately at every coordinate. Their rotations still miss a word having just one nonzero coordinate. In the other direction, the covering kernels in the table omit the unit vector at zero. For each proposed fixed shift $j$, rotating that vector by $j$ gives a word missed by that particular translate.

These examples probe the constructions and altered claims. The [full replay](../formal/README.md) checks the universal bound and attainment. The optional [hosted reader](hosted_replay.py) checks Linux logs against those sources and a supplied revision. It does not invoke Lean or authenticate the source of an archive.

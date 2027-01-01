# Checking the graph and cover examples

From the [problem directory](../) run [examples.py](examples.py) with Python 3.8 or newer. It uses standard-library fractions for the bounds and sets for the neighborhoods.

```sh
python -I -B verification/examples.py
```

Compare the output with these eight lines.

```text
Width 5 gives 51*tau <= 11*n + 8*m
Width 6 gives 11466*tau <= 2292*n + 1529*m
C15^3 has disjoint rows 0 and 7 linked through row 3
C15^3 needs four vertices. All 3375 ordered triples fail
At n=15, floor(n*1522/4557) = 5 and floor(n*3821/11466) = 4
K6 needs two vertices. The degree-six formula would allow only one
Five equal traces give six degree-five columns, three heavy on each side
C(60,54,19) >= 61. Scaled margins at 60 and 61 are -60 and 1469
```

## The graph on fifteen vertices

Number the vertices from 0 to 14. A row consists of the three vertices on either side of its index around the cycle. Rows 0 and 7 have no common vertex, but both meet row 3. The vertices $0,3,7,10$ meet every row, including their own four rows. The loop tries all $15^3$ ordered triples with repetition, so it also rules out choices with one or two vertices.

The degree assumption matters. In the complete graph on six vertices every singleton misses the row with its own label. Any pair works. The degree-five inequality allows two vertices there.

## What the numerical checks distinguish

* At minimum edge sizes five and six the script reconstructs the coefficients and compares both bounds when $m/n$ is $1$, $h$ and $h+1$. At the middle value they agree. Beyond it the uniform estimate at index $h$ wins.
* Five edges can give the same row after restriction to the vertex set. Counting only distinct rows would turn each degree five into degree one. The script reflects a split with three weights of $1/3$ and three zeros. The constant weights $1/6$ satisfy all the row sums but fail the heavy-column count.
* For $C(60,54,19)$ a transversal of the complements needs at least 20 points. The script compares $2292\cdot60+1529m$ with $11466\cdot20$. The positive margin at 61 only says that this inequality no longer rules out that many blocks.

See the [proof map and replay instructions](../formal/README.md) to check the corresponding Lean statements.

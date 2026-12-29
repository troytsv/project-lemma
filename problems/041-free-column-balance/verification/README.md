# Checking the examples

From the directory containing [Statement.lean](../Statement.lean), run the following with Python 3.11 or later. Both scripts use only the standard library.

~~~sh
python3 -I -B verification/patterns.py
python3 -I -B verification/examples.py
~~~

## The six-row obstruction

[patterns.py](patterns.py) lists all 512 binary rows on the columns $A_1,\ldots,A_4,B_1,\ldots,B_4,U$. It discards exactly the rows having $A_i=B_j=1$ for some $i\ne j$. The 70 legal rows give 132 required assignments on unordered pairs of columns. Reversing a pair reverses the labels and values together.

Consider the six demands for simultaneous ones on $A_1,A_2$, on $B_1,B_2$, and on each $A_i,B_i$. The six lists of rows satisfying them have sizes 8, 8, 2, 2, 2 and 2. They are disjoint. Thus no five rows can cover the six demands. A suite of six must choose one row from each list. Checking all 1,024 choices finds two covers in this order. The counts of ones in $U$ are 2 and 4, which rule out balance. Changing the zero in $U$ in the last original row to a one would lose $A_4=1,U=0$.

The extra row in the figure has all eight edge bits zero and $U=1$. It demonstrates the balanced optimum. For the stronger copying requirement, repeat the first row of the six instead. Coverage persists, three rows have $U=1$ and the very first entry in $U$ is one. Repeated tests are allowed.

The script also projects onto an ordered pair of bits for every length through six. When all four pairs occur, each value of the first bit occurs at least twice. This forces balance through length five. A lone column 111 has no partner and no pair to cover.

## The whole family and the freedom assumption

[examples.py](examples.py) tests the two deletion costs independently of the formula. For each deletion, color each surviving component in both possible orientations. Combine the possible class sizes by addition, retaining isolated vertices. The first deletion size allowing a coloring gives the ordinary extra cost. Requiring the sizes to differ by at most one gives the balanced extra cost. This checks 19 choices of part sizes with 5 through 11 vertices. An odd cycle, a disconnected graph and two disjoint edges in a four-vertex graph check the limits of the argument.

For every $6\le N\le19$ the script also builds both actual suites. Duplicating a vertex here means using its edge tuple twice, once with each value of $U$. The script checks all pairs, multiplicities of edge tuples, the number of ones in $U$ and the first row. It rejects a damaged suite with a repeated row replacing an essential test.

Finally take 0000, 0111, 1010, 1011, 1100 and 1101 in the order $x,y,z,t$. All pairs display all four assignments. Keeping the last three coordinates and copying one index leaves 210 choices of the index and three positions for ones in $x$. Of these, 132 preserve coverage when $x$ is free. None can also respect the hidden rule that $x$ is the exclusive OR of $y$ and $z$. Looking at pairs alone cannot certify freedom under arbitrary constraints.

The [Lean replay](../formal/README.md) proves the general results. These checks illustrate the exact model and examples.

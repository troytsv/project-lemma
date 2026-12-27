# PSPACE-Hardness of Chomp on Numerical Semigroups

[Paper](paper/paper.pdf) · [Formal statements](Statement.lean) · [Prior work](PRIORITY.md) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)

Deciding who wins is PSPACE-hard even if the input gives the entire gap table. The reduction also shows why fixing the first move would have left a gap in the proof.

**Can the first player win?** In Node Kayles, choose a vertex and remove it and its neighbours. In Number Chomp, start with a numerical semigroup $S$. Choose a positive member $x$ still present and remove every remaining member of $x+S$. In either game, a player without a move loses. This is the usual convention in which taking zero loses immediately.

The construction converts a finite graph, with vertices and edges listed explicitly, into a gap table. The first player wins at Node Kayles exactly when the first player wins on the new board. On these boards it suffices to try the least positive member $m$. The conductor, the first point beyond all the gaps, is strictly between $m$ and $2m$.

The hard direction is to rule out **every** positive opening when the graph is a loss. The board is infinite. Encoding the graph after one chosen move would leave the player free to start elsewhere.

## Try a seven-bit board

Read `0111001` from position zero. Ones are gaps. Beyond the last bit every number belongs to $S$, so here $S$ consists of $0,4,5$ and all integers from $7$ onwards. The least positive member is even and the conductor is $7$.

* **Start with 4.** The remaining positive numbers are $5,7,10$. The opponent takes $10$, leaving two incomparable numbers. Whoever takes one must give the other away.
* **Start with 5.** The remaining positive numbers are $4,7,8,11$. Against $4$ reply $7$, and against $7$ reply $4$. Either reply finishes the game. Against $8$ reply $11$, and against $11$ reply $8$. Either pair leaves $4,7$ for the opponent.

Thus the outcome at $m$ alone can give the wrong answer under the same conductor restrictions. This example illustrates why the proof needs a second step. The proof first realizes the graph game after $m$, then supplies replies to all competing openings in a losing instance.

## What follows

Schaefer's [Theorem 3.2](https://doi.org/10.1016/0022-0000(78)90045-4) gives the complexity of Node Kayles. Applying that external result to the reduction gives PSPACE-hardness for the unrestricted winner on explicit gap tables. Whether the general problem is in PSPACE remains open here. The construction charges for each output bit. Its size makes it unsuitable as a practical way to play the game.

## Reproduce the result

From this directory run the independent finite checks with Python. With Lean 4.36.0 available, run the formal checks separately.

```sh
python3 -B verification/verify.py
cd formal
python3 -u -B replay.py
```

The [verification record](PUBLICATION.md) explains what the computations test, how the proof reaches the original games and which complexity result is used from the literature.

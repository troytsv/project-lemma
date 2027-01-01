# Which six points complete a packing of 39 blocks?

A **block** is a set of six points chosen from 1 through 20. In a **packing** no triple occurs twice, so distinct blocks share at most two points.

Suppose you have a packing of 39 blocks. Points 3, 4, 5, 6, 9 and 10 each occur eleven times. The rest occur twelve times each. Can those six points go together without repeating a triple?

**Yes. In every packing of 39 blocks, exactly six points occur eleven times. They form the unique block you can add.** One pass through the blocks finds it.

## Two choices for block 38

Divide the points in order into five groups of four. Take two points from each of three groups. Write `135` for groups 1, 3 and 5.

Read one bit per chosen group in increasing order. At each group, name the four **other** groups $a,b,c,d$ in increasing order. Use the row for the other two chosen groups. The bit picks two local positions.

| Other two groups | Bit 0 | Bit 1 |
| --- | --- | --- |
| $ab$ or $cd$ | 1, 2 | 3, 4 |
| $ac$ or $bd$ | 1, 3 | 2, 4 |
| $ad$ or $bc$ | 1, 4 | 2, 3 |

For `135` with bits `100`, group 1 sees groups 3 and 5 at $b,d$, so take 2 and 4. For group 3 the other two chosen groups are $a,d$, so take 9 and 12. For group 5 they are $a,c$, giving 17 and 19.

Use `001`, `010`, `100` and `111` on all ten group triples. These strings have an odd number of ones. Together they give the **plain** packing of forty.

- On the same group triple, two different strings agree in exactly one position, giving two common points.
- If two triples share two groups, the changed name selects a different table row in both. Different rows give one common point apiece.
- One shared group alone contributes at most two points.

Keep only `111` on `123` and all 36 blocks on the other triples. From those 37 blocks try either addition on `123`.

| Choice | Points | What happens next |
| --- | --- | --- |
| `001` | 1, 2, 5, 6, 11, 12 | Add `010` to get the opening example. The six points used eleven times recover `100`. |
| `000` | 1, 2, 5, 6, 9, 10 | This block and `111`, which takes 3, 4, 7, 8, 11, 12, partition the first twelve points. |

The second choice gives a **maximal** packing of 38. Points 13 through 20 already occur [twelve times, the maximum](verification/README.md#why-twelve-is-full). A new block could use at most two points from each of the two disjoint blocks, only four in all.

## Why the rule always works at 39

The maximum of forty appears in [Best et al., Table II C (1978)](PRIORITY.md#the-size-bounds). Write a block as a binary word with six ones. Blocks sharing $s$ points differ in $12-2s$ places, at least eight. Delete one coordinate. The blocks through that point now have five ones, the others six. Distances within either class stay unchanged. The table at length 19 gives bounds of twelve and 28 respectively.

Thus each point occurs at least $39-28=11$ and at most twelve times. The shortfall $20\cdot12-39\cdot6=6$ leaves six **low** points with eleven occurrences and fourteen **full** points with twelve. Could three low points already occur together?

The [proof](paper/paper.pdf) finds groups from the packing itself. Two points are **partners** if four blocks contain both. Each full point has three partners. Together they form a group of four. When two full points are partners, their groups coincide.

- A low point has at most two full partners. A group containing a low point must therefore have at least two low points.
- If all four points are full, each block touching the group uses exactly two of them. Remove those $4\cdot12/2=24$ blocks. Each outside point occurs with each group member three times, so loses six occurrences.

That leaves six occurrences per outside full point and five per low point. For a surviving block with $j$ low points, the other fourteen contain its points $5(6-j)+4j=30-j$ times. Thus $30-j\le 14\cdot2$. All fifteen survivors need at least two low points. The $6\cdot5=30$ available occurrences force exactly two in each.

A block with three or more low points would therefore meet every all-full group in two points. Mark all six low points and also the full points of this block, at most three. Every group has at least two marks. Counting one group per full point with repetitions gives at least $14\cdot2=28$ marks. But each low point is counted at most twice and each full point at most four times. That allows only $6\cdot2+3\cdot4=24$. So the six low points are safe to add.

## How many blocks can two maxima share?

By the [agreement bound](formal/SharpClient.lean), distinct packings of forty on the same labels share at most **36 blocks**. Our 37 blocks already determined the only possible forty, yet a legal move could prevent us from reaching it.

Replace the four plain strings on `123` by `000`, `011`, `101` and `110`. Any two new strings still agree in exactly one position. This **mixed** packing has exactly 36 blocks in common with the plain one. No permutation of the points identifies them. Try the [five-point test](verification/README.md#why-renaming-fails). The two examples do not give a classification of all maximum packings.

[Formal statements](Statement.lean) · [Check the examples](verification/README.md) · [Replay the proof](formal/README.md)

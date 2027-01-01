# Checking the twenty-point examples

From the directory containing [the guide](../GUIDE.md), run [examples.py](examples.py) with Python 3.8 or later. The script uses only the standard library.

```sh
python -I -B verification/examples.py
```

The program constructs the blocks from the [group table](../GUIDE.md#two-choices-for-block-38). It checks all twenty triples of each block for repeats across blocks. Compare the output with these eight lines.

```text
40 blocks in each packing with 36 in common
38 blocked. Points 13 to 20 are full. Blocks 000 and 111 allow only 2 + 2 = 4.
38 extendible. Restore 010 and then 100 on groups 1, 2, 3.
39 blocks. Points of degree eleven 3 4 5 6 9 10
001 to 000 clashes with 010 on 1 2 9 10
111 to 000 clashes with 100 on 5 6 9 10
Plain. Every block meets these points evenly 1 5 9 13 17
Mixed. Point counts in the six blocks 1 5 3 3 3 1 1 1 3 1 1 1 3 1 1 1 3 1 1 1
```

## Why twelve is full

If thirteen blocks contained one point, deleting it from those blocks would give thirteen five-sets on nineteen points. Two of them could share at most one point. There are only $\binom{13}{2}=78$ pairs of sets.

A point occurring $d$ times accounts for $\binom{d}{2}$ such pairs. Moving one occurrence from a larger count to a smaller one reduces the sum whenever their gap is at least two. Spread the 65 occurrences as evenly as possible. Even this minimum is $11\binom{3}{2}+8\binom{4}{2}=81$, a contradiction.

In the blocked packing, points 13 through 20 each occur twelve times. A new block must avoid them. The program checks that `000` and `111` partition the remaining twelve points. A new block could use at most two points from each.

## Reading the changes

On groups `123` the string `100` takes positions 3 and 4 in group 1, then positions 1 and 2 in groups 2 and 3. These are exactly the six points in line four. In [TwentyData.lean](../formal/TwentyData.lean), printed point $p$ is bit $p-1$, so this block has hexadecimal mask `0033c`. The rightmost digit represents group 1.

Lines five and six change a single block of the plain forty. Each change leaves a second block with four points in common with the new one. Switching the whole quartet removes both conflicts. One can also obtain this switch from [Brouwer and Polak, Section 5.1](https://ir.cwi.nl/pub/30365/30365.pdf#page=9) by translating their codes and keeping the words of weight six.

## Why renaming fails

Mark 1, 5, 9, 13 and 17, the first point in each group. A zero bit selects the marked point. The four strings used in the plain packing have either zero or two zeros, so every block meets the marked set evenly.

In the mixed packing take `000` on `123` and `100` on each of `124`, `125`, `134`, `135` and `145`. The last line counts the occurrences of the twenty points in those six blocks. Every count is odd. Any five points therefore contribute an odd total. If a permutation took the mixed packing to the plain one, the five points sent to the marks would meet each of these six blocks evenly, giving an even total.

## Where to check the general claims

The script checks fixed examples. The [Lean statements](../Statement.lean) use points numbered 0 through 19. The completion and agreement bounds allow arbitrary packings, with no assumption that the group table produced them.

| Question | Proof |
| --- | --- |
| Which block completes any 39, and is it unique? | [ReadShort.actual_row and ReadShort.unique_row](../formal/ThirtyClient.lean) |
| Can 38 be maximal? Can 39? | [ReadSharp.result and ReadSharp.next_size](../formal/SharpClient.lean) |
| How many blocks can two distinct maxima share? | [ReadAgreement.limit and ReadAgreement.example_pair](../formal/SharpClient.lean) |
| Which examples attain forty? | [ReadTwenty.bound, ReadTwenty.plain and ReadTwenty.mixed](../formal/TwentyClient.lean) |
| Can renaming the points identify them? | [ReadTwenty.parity and ReadTwenty.no_renaming](../formal/TwentyClient.lean) |

The last test concerns permutations of the twenty points. It does not classify all packings of forty or all distance-preserving maps between codes.

The [hosted replay reader](hosted_replay.py) checks the consistency of supplied proof records. The origin of those records must be verified separately.

[Replay the proof](../formal/README.md) · [Read the paper](../paper/paper.pdf)

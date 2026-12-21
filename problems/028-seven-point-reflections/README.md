# Reflections and Erasures for Seven Progression-Free Integers

[Paper](paper/paper.pdf) · [Article](https://troytsv.github.io/project-lemma/papers/028/) · [Theorem statements](Statement.lean) · [Proof and reproduction guide](formal/README.md) · [Prior work](PRIORITY.md) · [Verification record](PUBLICATION.md)

**Which of seven integers should you erase to make the set of reflections as small as possible?** Reflecting $b$ about $a$ gives $2a-b$. Use all 49 ordered pairs, including the seven choices with $a=b$, and count each result once. Erasing a number removes it from both roles.

Suppose the seven numbers are distinct and contain no nonconstant three-term arithmetic progression. The minimum is **33**. Here are all the ways of attaining it, up to translating and multiplying by a nonzero integer.

| Set | Members | Best count after one erasure | After erasing 12 and then 10 |
| --- | --- | ---: | ---: |
| $P$ | 0, 1, 3, 4, 9, 10, 12 | 27 | 27, then 20 |
| $Q$ | 0, 1, 3, 7, 9, 10, 12 | 26 | 27, then 19 |

## Choosing an end

The first gap in each row is 1. The last is 2. Remove the extreme number on the side with the larger gap, then remove its neighbour on that same side. This gives the sharp uniform guarantees of 27 and 20. Even if you can erase any two numbers, no pair in $P$ gets below 20. In $Q$ you can do better on the first step by erasing 10 first.

A negative scale switches the ends. Applying $x\mapsto 5-3x$ to $P$ gives
$\{-31,-25,-22,-7,-4,2,5\}$. Now the larger gap is on the left. Remove $-31$ and then $-25$.

Try a different choice in $P$. Its reflections fill the integers from $-12$ through $24$ except for $-11,-5,13,22$. Erasing 1 loses exactly $-8,-7,1,7,19,23$. That leaves 27. One way to check this is to cross out row 1 and column 1 of the reflection array and count the entries that no longer occur anywhere.

```python
def reflections(A):
    return {2*a - b for a in A for b in A}

P = {0, 1, 3, 4, 9, 10, 12}
print(sorted(reflections(P) - reflections(P - {1})))
print([len(reflections(P - {x})) for x in sorted(P)])
```

The second line gives `[28, 27, 28, 29, 27, 28, 27]`. Every admissible set outside the family of $P$ admits an erasure losing at least seven values.

## When the initial count is larger

For each upper bound $m$ on the starting count, the second row is the least number we can guarantee after choosing **one** point to erase. Below 33 there are no qualifying sets.

| $m$ | 33–34 | 35 | 36 | 37–38 | 39 | 40–41 | 42–44 | 45–46 | 47–48 | 49 or more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Guarantee | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 |

In particular **35 is the largest starting bound that guarantees 28**. The set $\{0,3,4,10,12,13,18\}$ starts at 35. Removing either endpoint leaves 30, while removing 3 leaves 27. [Table 5](paper/paper.pdf#page=7) gives examples proving that each increase in the guarantee is necessary.

## How can finitely many checks cover unbounded integers?

A repeated output $2x-u=2y-v$ forces $v-u=2(y-x)$. After normalization, a count of at most 36 with at least two numbers of each parity forces two pairs of the same length and a pair of twice that length. The three possible ways the ends can meet give the three starting forms on [page 4](paper/paper.pdf#page=4). Each new equality eliminates one parameter. When only two parameters remain, all further coincidences must have one common direction. This leaves a finite list of directions even for sets with enormous gaps.

The difficult starting count is 38. Averaging over the seven erasures allows 31, but a closer look at the two parity classes rules it out. The example on [page 7](paper/paper.pdf#page=7) shows that 30 is attainable.

The proof uses [the earlier six-integer minimum](https://github.com/troytsv/project-lemma/releases/tag/six-point-reflections-v1.0.0) when just one point has its parity. The [later six-point paper](https://hexagonmath.org/pdf/2612.04557v1#page=5) gives a second way to continue an erasure once six points have at most 27 reflections. At the seven-point minimum the gap rule improves the resulting five-point guarantee from 21 to 20.

The examples themselves have a [long history](PRIORITY.md). The questions here concern minimization over **all** diameters and optimal erasure. The argument uses order and parity. It gives no seven-point conclusion in prime fields. [AI contributions](../../AI_DISCLOSURE.md) and [licenses](../../LICENSING.md) apply.

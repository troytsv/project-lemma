# The Maximum Order of a Pair Covering with Sixteen Blocks

**040 · [Paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Prior work](PRIORITY.md)**

How many people can meet in sixteen groups if every pair must meet at least once? With room for 24 per group, the answer is **81**. For 81 people, [fourteen groups fall short](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.5) and [fifteen suffice](https://github.com/troytsv/project-lemma/releases/tag/fifteen-block-maxima-v1.0.1). Adding a sixteenth group still leaves at least one pair apart among 82 people. The [La Jolla archive](https://doi.org/10.5281/zenodo.24119701) gives a covering of 82 with seventeen groups, so the minimum jumps from fifteen to seventeen.

## The rule for every capacity

For an integer capacity $k\ge 3$, start with $\lfloor 31k/9\rfloor$. Subtract one if the remainder of $k$ on division by 27 belongs to

$$
\{3,7,8,9,12,13,14,18,19,23,24,25\}.
$$

Skip the subtraction at $k=13$ itself. The result is the largest possible population $M(k)$.

| Capacity | 3 | 8 | 12 | 13 | 19 | 24 | 27 | 40 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum population | 9 | 26 | 40 | 44 | 64 | 81 | 93 | 136 |

The [model](formal/C16Board.lean) allows empty or repeated groups. Delete people to reach any smaller population $v$. When $v\ge k$, fill each group to size $k$ and discard duplicate groups. Thus $C(v,k,2)\le 16$ exactly when $v\le M(k)$. Here $C(v,k,2)$ is the fewest distinct $k$-subsets that together contain every pair.

## Why 13 is different

Represent each person by the set of groups they attend. Every two such sets must intersect. The [construction data](formal/C16Data.lean) give one list for each starting capacity from 3 to 29. One fixed list of 93 attendance sets can be appended each time the capacity increases by 27. The lists are chosen so that each new person meets everyone already present.

At 13, the repeatable construction serves 43. A separate design by Jan de Heer and Steve Muir serves 44. At 40, the repeatable construction serves $43+93=136$. Appending that list of 93 to the 44-person design leaves 687 pairs apart. Ruling out **every** possible arrangement for 137 takes the [upper bound](formal/C16Sharp.lean).

The proof gives each attendance set a weight equal to the number of people using it, divided by $k$. It can shift weight onto fewer sets while keeping each group within capacity. A set that loses its weight can still restrict who meets whom. Keeping those sets in the argument lets the proof return to the original, integer counts.

## Build the sixteen groups

Run this Python example from this directory to obtain the groups at capacity 40. Each entry of the list represents a different person, including entries with equal values. Bit $j$ records attendance in group $j$.

```python
from pathlib import Path
from verification.people import read_data, realize, uncovered

data = read_data(Path("formal/C16Data.lean").read_text(encoding="utf-8"))
k = 40
copies, offset = divmod(k - 3, 27)
people = data["special"] if k == 13 else data[f"seed{offset + 3}"] + copies * data["packet"]
groups = realize(people)
assert max(map(len, groups)) <= k
assert not uncovered(range(len(people)), groups)
print(len(people))  # 136
for j, group in enumerate(groups):
    print(j, sorted(group))
```

The quick checks below test constructions, examples and the arithmetic of the formula. The [proof guide](formal/README.md) gives the Lean replay for all capacities and the [28 statements](formal/theorem-contracts.json) checked along the way.

```sh
python3 -I -B verification/physical.py
python3 -I -B verification/residues.py
```

[Credits and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · `sixteen-block-maxima-v1.0.0` · 28 December 2026

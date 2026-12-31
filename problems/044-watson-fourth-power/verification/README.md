# Checking every matrix entry

From the problem folder run

```sh
python3 -I -B -X utf8 verification/physical.py
```

[The program](physical.py) uses Python's standard library. It reads no witnesses or proof objects. Use Python 3.11 or newer. On Windows replace `python3` with `py -3`.

## Two partitions of the fourth power

The expected entries come from multiplying the printed matrix digits. Independently, the program generates the six unordered pairs of the letters `0,1,2,3` and reconstructs each rectangle from the incident edges. For each of the \(625\times1296\) cells it adds one for every rectangle containing that cell. Each partition has 104,976 cells hit once and 705,024 cells left untouched.

Both partitions keep 369 rows as singletons. With fixed odd parity, eight extreme words never occur, so 248 full stars are needed and the total is 617. With the paired rule, exactly the 16 words of the form `aabb` are absent. That leaves 240 full stars and gives 609 rectangles without adjoining any center.

The table check recovers the centers from the erased rows of the actual rectangles. The rows are `*100`, `0*00`, `01*0` and `010*` in that order.

| Column | Centers serving the four rows |
| --- | --- |
| `01 12 02 03` | `0100 0100 0100 0100` |
| `02 12 02 03` | `2100 0200 0120 0103` |

## Attaching centers and grouping suffixes

For the larger arrays one bit represents each column. The program forms the target masks by repeating or zeroing copies according to the printed rows. It constructs the proposed masks separately by incidence and endpoint parity. For each row, it tests for overlaps and hits on zeros before taking unions. It then compares all row masks, including every column position.

| Length | Fixed odd stars, with permanent centers attached | Singleton rows | Total |
| --- | ---: | ---: | ---: |
| 2 | 14 | 15 | 29 |
| 3 | 60 | 73 | 133 |
| 4 | 248 | 361 | 609 |
| 5 | 1,008 | 1,829 | 2,837 |

At length five, group the 256 rows starting with a wildcard and having exactly one wildcard in the four-letter suffix. The paired rule on the suffix gives 240 rectangles. The new total is \(1008+1008+240+565=2821\). The program checks all 24,300,000 cells for each of the two length-five constructions. It also checks that the grouped construction violates the full-star restriction.

The program accepts a label split into two disjoint parts and accepts empty products. It detects altered matrix entries, misplaced omissions with the same count, missing and repeated hits, and a hit on a zero. It separately rejects attaching a different center even if every cell involved is a one. At length one, five labels already suffice, showing why the minimum formula needs the length hypothesis. See the [Lean proofs and replay](../formal/README.md) for the general assertions.

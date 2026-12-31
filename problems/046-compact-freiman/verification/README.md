# Reading the six-point example

From the repository root, with Python 3.11 or newer, run

```sh
python3 -I -B problems/046-compact-freiman/verification/examples.py
```

The script uses only the standard library. It compares the partitions of the 21 unordered pairs for the integer labels and the grid points from Figure 1. It also checks the determinant, the affine label formula and the example on page 2 that passes only the forward implication.

The coordinate test examines the $3^6$ assignments in $[0,2]$ and the $4^6$ assignments in $[0,3]$. The first group admits exactly the three constants. Both coordinates from Figure 1 occur in the second. These are tests of one coordinate preserving the midpoint relations. The coordinates together must also distinguish different sums.

The [proof](../formal/README.md) handles arbitrary integer coordinates, the cost obstruction and all larger sizes. The finite script accompanies the proof and is unnecessary to its validity.

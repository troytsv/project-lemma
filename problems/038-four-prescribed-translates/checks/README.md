# Which rows give equality?

Run `python four.py` from this directory with Python 3.9 or later. The script uses only the standard library. It illustrates the recovery rule in Section 6 of *Four prescribed translates of a progression-free set*. The Lean proof is checked separately.

For rows S and shifts T, the result R is the greatest subset of S with |R + T| = 2|R|. Every subset giving equality lies in R. The table shows n = |S|, B = |S + T|, the number m1 of sums with just one representation, and delta = B − 2n. A true strict test guarantees a square and nonempty R. Each representation is an ordered pair from S × T.

Try `python four.py --case integer`. Ignoring the square test, a first round of deleting rows with a unique sum leaves row 0. This is `raw`. A second round removes it. The square test alone gives `R = []` here. The script computes `raw` too so you can compare. On a square, one simultaneous round always suffices. A square is a translate of {0,a,b,a+b} with distinct nonzero directions of order three, neither the negative of the other.

- `--case 21` passes only 5m1 < n. `--case 24` passes both that test and 20delta < n. Both keep 20 rows. The separate input `--case 20` has 5m1 = 20delta = n and keeps 16 rows. Neither strict test is necessary.
- `--case 73` removes the rows at heights 1 and 2. The original heights contain a progression even though the points do not.
- `--case product` has 16 shifts and no unique sums, but R is empty. The test 5m1 < n applies only to four shifts. The dash marks this restriction.
- `--case grid` gives Figure 1. `empty`, `fork8` and `fork11` give the empty boundary and the arrays of Examples 8 and 11.

## Your own finite sets

Save this example as `board.json` in UTF-8 and run `python four.py --file board.json`.

```json
{"moduli":[3,3,0],
 "S":[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1]],
 "T":[[0,0,0],[1,0,0],[0,1,0],[1,1,0]]}
```

Here the four rows at height zero survive. The isolated point contributes four unique sums, so n = 5, B = 12, m1 = 4 and delta = 2. The JSON result lists the surviving rows in `R` and their count in `kept`.

Use one modulus per coordinate. A positive integer m means arithmetic modulo m and zero means ordinary integer addition. For integers use `[0]` and points such as `[-9]`. Enter integer coordinates only. Rows and shifts must each be distinct after modular reduction. S may be empty. T needs at least four points. In each set separately, x + z = 2y must imply x = y = z, even when x = z. The program checks these conditions and reports points in least nonnegative residues for modular coordinates. It is intended for small examples. Checking progressions takes quadratic time in each set's size at fixed dimension.

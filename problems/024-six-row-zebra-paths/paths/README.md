# Constructing longest zebra paths on six rows

Open the [offline walkthrough](walkthrough.html) in a browser. To compare two routes with identical omissions, switch between patterns 1 and 136 on the 32-column board. They agree through C18 at visit 46, then take different jumps.

A zebra jump changes one coordinate by 2 and the other by 3 in absolute value. A path never revisits a square. The endpoints are free.

Run these commands with Python 3 from this directory. On Windows, use `py -3` in place of `python` if needed.

```text
python -B zebra.py 14
python -B zebra.py 44 --transpose
python -B zebra.py 56 --choices 1 base 136
python -B zebra.py 14 --visits 20
python -B zebra.py 0
python -B check.py
python -B patterns.py
```

The grid numbers visits from 1 and prints a dot for each unused square. `--transpose` displays the same path on a board with six columns. `--visits` takes an initial segment, including zero visits. Width zero gives the empty path.

| Width | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Visits | 0 | 1 | 1 | 2 | 5 | 26 | 31 | 36 | 41 | 48 | 56 | 62 | 68 | 74 |

At widths at least 14, the number of visits is 6n − 4 if n is 2 modulo 4, and 6n − 3 otherwise.

## Witness data and insertion

[witnesses.json](witnesses.json) contains one ordered path for each width from 1 through 31 and nine ordered strip paths. All coordinates in the file are zero-based row and column pairs. The paths for widths 1 through 19 are used directly.

For n ≥ 20, write n = b + 12q with 20 ≤ b ≤ 31, and start from the path at width b. Cut immediately before column 10. For a strip path, call its first square R and call its last square shifted 12 columns left L. The nine pairs (L,R) are exactly the edges crossing the cut on every seed used for insertion.

For one insertion, move the squares on the right 12 columns right. Replace each crossing by its strip path between L and the translated R, traversing the strip in the reverse direction when the seed crosses from right to left. The first and last jumps are the original crossing and its translate. The strips partition all 72 new squares. At the original cut the same nine crossings remain, so the construction repeats. Each repetition adds 72 visits and preserves the width modulo four. The command constructs all q copies in one pass.

## Choosing different strips

[alternatives.json](alternatives.json) lists 136 alternative patterns in order. Each entry gives five paths on a strip with columns 0 through 11. To place the strip at the original cut, add 10 to the columns and append the four unchanged paths from the end of `witnesses.json`. Every pattern partitions the same rectangle and gives each of the nine paths its original start and end.

Use `--choices` with exactly q entries, one for each inserted rectangle from left to right. Each entry is an integer from 1 to 136, or `base` for the original pattern, which is also entry 79. Without this option the command uses the original pattern throughout. All choices join on the same endpoints. A crossing in the seed that goes from right to left traverses the chosen rectangles from right to left and each of their paths in reverse. The seed visits and the unvisited squares therefore stay the same after translating the seed's right half.

The 136 patterns are distinct when each path is read from its prescribed start. Restricting the finished ordered path to a single inserted rectangle and splitting it at excursions outside the rectangle recovers the nine paths there. Thus the left-to-right choices of the 136 numbered alternatives give 136^q distinct ordered paths from the same seed.

## Checks and proof scope

[patterns.py](patterns.py) reconstructs the five variable paths from the ten prescribed endpoints, then checks the resulting set against the list. The proof uses only the existence of 136 different choices.

The checker verifies the coordinates, distinct visits, and squared jump length 13. It checks the strip partition, both strip boundaries, the exact crossing multisets, and compares the command's construction with single-strip insertions repeated up to five times for each eligible seed. It checks all supplied paths, 60 expanded boards, reversals, transposes and seven deliberately invalid inputs.

It also checks the 136 alternatives at width 32 and four selections at larger widths. For each selection it checks the prescribed start and end squares, reads each chosen pattern back in both traversal directions, and verifies the original seed order and translated holes. Five additional invalid inputs exercise the alternative checks.

For widths n ≥ 10 with n congruent to 2 modulo 4, the checker also checks the midpoint rule. Mark the middle two rows and mark the squares in the second and fifth rows whose zero-based column is 2 or 3 modulo 4. The sole jump with both ends marked is the one from visit 3n − 2 to visit 3n − 1.

The insertion argument establishes the construction at arbitrary widths. The finite checks exercise its implementation. The paper supplies the upper bounds and the proof of the midpoint rule.

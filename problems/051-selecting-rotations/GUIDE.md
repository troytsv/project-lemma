# How 36 starts can beat 44

Put a one at positions 24, 25, 26 and 27 of a 48-bit word. Put zeros everywhere else. Write the positions in four rows, stepping by four along each row.

| Row | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 4 | 8 | 12 | 16 | 20 | **24** | 28 | 32 | **36** | 40 | 44 |
| 1 | 1 | 5 | 9 | 13 | 17 | 21 | **25** | 29 | 33 | **37** | 41 | 45 |
| 2 | 2 | 6 | 10 | 14 | 18 | 22 | **26** | 30 | 34 | **38** | 42 | 46 |
| 3 | 3 | 7 | 11 | 15 | 19 | 23 | **27** | 31 | 35 | **39** | 43 | 47 |

The bold columns show the ones and the four successful starts. To see why, choose a start in one row. Read that row cyclically from the start, numbering offsets from zero. Each of these lists must pick up an even number of ones.

- 1, 2, 4, 5, 7, 8, 10, 11
- 0, 4, 6, 10
- 0, 3, 8, 11

Only offset 9 is missing from all three lists. The row has a single one in column 6. Starting at column 9 puts it nine steps ahead, since $9+9=6$ modulo twelve. Every other start fails some check.

## What survives erasure?

Keep the top three rows. Every word gets at least one hit in each of them by [Lemma 4](paper/paper.pdf#page=3). We can lose any two starts. Our word shows why three losses can be fatal. Losing 36, 37 and 38 removes all its hits from the selected rows.

Now start with all 48 positions and drop column 9. The same word defeats all 44 remaining starts.

## Why counting whole rows is exact

Given an arbitrary selection, choose one missing start in each incomplete row and one arbitrary start in each complete row. Put the sole one of each row nine steps after the chosen start. The row calculations never interfere. The resulting word has one selected hit in each complete row and none elsewhere.

This also distinguishes any two positions. Make one a hit and the other a miss by choosing the successful start on each of their rows. Thus they correspond to different shifted subspaces.

The [general argument](paper/paper.pdf#page=3) needs just a short covering system and one word with a unique hit. [The examples](verification/README.md) show a second system at the same length and codimension where omitting even one position can be fatal.

[Paper](paper/paper.pdf) · [Earlier work](PRIORITY.md) · [What Lean checks](PUBLICATION.md)

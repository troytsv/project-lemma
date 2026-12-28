# Longest Zebra Paths on Seven and Eight Rows

[Paper](paper/paper.pdf) · [Build a path](paths/README.md) · [Interactive example](paths/choices.html) · [Theorem statements](Statement.lean) · [Verification](formal/VERIFICATION.md)

A zebra changes one coordinate by two and the other by three, with either sign. A path can cross itself but cannot reuse a square. Both endpoints are free. How many squares can it visit, including the starting square?

On **seven rows**, the maximum is $6n$ at every width $n$ from 8 onward. At these widths, a longest path makes just one jump within the middle three rows. At even widths it happens halfway through. At odd widths the starting colour fixes which of two neighbouring positions it occupies.

On **eight rows**, the number of missed squares repeats every six columns from width 9 onward.

| Width modulo 6 | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| Squares missed | 7 | 7 | 8 | 9 | 8 | 7 |

The starting widths are sharp. These are the small maxima.

| Columns | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Seven rows | 0 | 1 | 1 | 3 | 12 | 29 | 36 | 39 | 48 |
| Eight rows | 0 | 1 | 1 | 3 | 12 | 34 | 41 | 48 | 55 |

The [proof files for Paper 024](https://github.com/troytsv/project-lemma/releases/tag/six-row-zebra-paths-v1.0.0) already establish that Kumar’s 111 visits on the 8 × 15 board are optimal. The ladders in Figure 1 extend to width 21, where the maximum is 159 visits. On the 7 × 40 board there are at least **1,073,741,824 different sets of visited squares** among longest paths from B0 to F1. Figure 4 shows how one choice works.

[Paper 009](https://troytsv.github.io/project-lemma/papers/009/) gives the path definition. [Paper 024](https://troytsv.github.io/project-lemma/papers/024/) treats six rows. See [prior work](PRIORITY.md) and the [verification record](PUBLICATION.md).

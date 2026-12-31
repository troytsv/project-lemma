# 047 · What stops the next block?

[Small divisible leaves and the gap below a Steiner system](README.md) · [Article](https://troytsv.github.io/project-lemma/papers/047/) · [Paper](paper/paper.pdf) · [Proof map](PUBLICATION.md)

## Try it with eight labels

A block is a group of four labels. It covers four triples, obtained by leaving out one label at a time. Two blocks may share a pair, but they may never share a triple.

Start with the numbers 0 through 7 written in binary with three digits. Keep each group of four distinct numbers for which every digit column has an even number of ones. For example, 0145 works.

| Label | Binary |
| --- | --- |
| 0 | 000 |
| 1 | 001 |
| 4 | 100 |
| 5 | 101 |

For any three labels, the fourth is forced, digit by digit. It differs from each of the three because the other two are different. Each of the 56 triples occurs exactly once. We have 14 blocks.

## Remove two

Take out 0123 and 0145. They share the pair 01. Try making a new block on 012. The extra label must complete the other three triples too. Only 3 works. We have recovered 0123. The four triples still missing make 0145.

The theorem says **any** legal set of twelve blocks on these labels can be completed, even if we have no idea where it came from.

## Remove four and add one

Start over. The block 0124 was absent. Locate its triples.

| Triple | Block currently covering it | Extra label |
| --- | --- | --- |
| 012 | 0123 | 3 |
| 014 | 0145 | 5 |
| 024 | 0246 | 6 |
| 124 | 1247 | 7 |

Remove those four blocks and insert 0124. The eleven blocks now present leave twelve triples uncovered. Each uncovered triple has exactly one label outside 0124.

Try to make a block from four uncovered triples. With zero or one outside label, the proposed block contains a triple wholly inside 0124. With two or more outside labels, it contains a triple with at least two. In either case a triple has already been used.

This is the difference between **maximal**, meaning no single addition works, and **maximum**, meaning as large as possible. On eight labels the two largest sizes of maximal packings are 14 and 11. The gap is always $t$ when a Steiner system with blocks of size $t+1$ exists, $t\ge2$, and there are at least $t+2$ points.

[Check all 56 exchanges](verification/README.md) · [Read the argument](paper/paper.pdf#page=3)

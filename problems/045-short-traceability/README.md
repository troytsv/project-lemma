# Short traceability codes with one or two extra coordinates

**045 · [Article](https://troytsv.github.io/project-lemma/papers/045/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

A group of at most $t$ parents builds a word by picking a parent's letter at each position. The code traces the group if **every** codeword tied for the most matches belongs to the group. The test must pass for every nonempty group and every word it can build.

With up to three parents, switching from four to five positions never increases the largest possible code. Whether all five positions can vary in a largest code depends on the alphabet.

## Ten words on nine letters

At strength three, the following code is as large as possible. The space in each line separates two five-letter words.

```text
01111  02222
10333  20444
33055  44066
55507  66608
77770  88880
```

In each column, only zero occurs twice. Each word has just one zero. An outsider can therefore match in at most one position. Someone in the group must supply at least two of the five letters.

To see why a tie matters, replace `10333` with `00333`. The three unchanged parents `01111`, `20444` and `77770` can supply `00140`, taking positions 1 and 3 from the first parent, 2 and 4 from the second, and 5 from the third. They score 2, 2 and 1. The changed outsider scores 2 instead of 1. That tie suffices for failure.

With ten letters we can add `99999` to the original list, reaching eleven without a constant column. Twelve are possible, but every twelve-word solution must have a column in which all twelve words agree.

## Exact bounds

For $j\ge1$ write

$$
D_j(q)=\max\{q,q-1+\lfloor(q-1)/j\rfloor\}.
$$

| Length | Strength | Alphabet | Restriction | Largest size |
| --- | --- | --- | --- | --- |
| $t+1$ | $t\ge2$ | $q\ge1$ | None | $D_t(q)$ |
| $t+2$ | $t\ge3$ | $q\ge1$ | None | $D_t(q)$ |
| $t+2$ | $t\ge3$ | $q\ge2$ | No constant column | $D_{t+1}(q)$ |

For the last two rows with $q\ge2$, divide $q-1=tk+s$, $0\le s<t$. A constant column is forced in **every** largest unrestricted code exactly when $k\ge2$ and $s<k$. The last exception is $q=t^2$.

The [proof](paper/paper.tex) starts by marking positions where another word has the same letter in that column. Its structural theorem assumes that every column contains a repeated letter. The size bounds apply without the assumption, since more than $q$ words force a repetition in each column.

[Earlier work and limits](PRIORITY.md) · [Contributions and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · Preprint `short-traceability-v1.0.0` · 31 December 2026

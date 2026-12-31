# Check the examples on the words themselves

From `problems/045-short-traceability`, run

```sh
python3 -I -B -X utf8 verification/examples.py
```

The [script](examples.py) uses only the Python 3.11+ standard library.
It finishes with `PASS 045 word checks` on success.

For each code tested exhaustively, `inspect` visits every nonempty
coalition of size at most the strength. It takes the product of the
**distinct** letters supplied in each column. Thus a test is a pair
of a coalition and a descendant, even if several assignments of suppliers
produce that descendant. The same descendant from two different
coalitions counts twice. An outsider tied with the best parent is a failure.

## Reproduce a tie

The following optional check uses the ten words on nine letters from
the article. The parents are `01111`, `20444` and `77770`.
They supply `00140` and score 2, 2 and 1. Changing the outsider
`10333` to `00333` raises its score from 1 to 2. Run this from the same
directory in a POSIX shell.

```sh
python3 -I -B -X utf8 - <<'PY'
from runpy import run_path
f = run_path("verification/examples.py")
old = f["grouped"](4, 9)
new = old[:2] + f["words"]("00333") + old[3:]
for book, score, defeat in [(old, 1, False), (new, 2, True)]:
    found = f["witness"](book, 3, (0, 3, 8), 2, "00140", (2, 2, 1, score))
    f["check"](found == defeat, "nine-letter comparison")
print("Nine-letter comparison passed")
PY
```

## What the main script checks

* In Table 1, parents `01111`, `10122` and `02233` can supply
  `00212`. All three and the outsider `00000` score two. Changing
  the third parent to `02133` and the descendant to `00112` breaks
  this particular tie. The latter test concerns just that play.
* With strength three and alphabets of sizes 5 through 10, the script
  checks the grouped construction at length four, then the same words
  with a constant prefix, and separately the five-column construction
  with every column varying. At nine letters the two five-column sizes
  are both ten. At ten letters they are twelve and eleven.
* In the twelve-word example, changing `90111` to `00111` lets
  `00111`, `91044` and `92055` supply `90145`. The outsider
  `90333` ties all three. In 19,492 coalition and descendant tests,
  the highest outside score ties the best parent 234 times and never
  beats it. A test allowing ties would accept this altered code.
* An injective column is compatible with either outcome. The script
  checks both. It also checks the nine ternary words
  $(a,b,a+b,a+2b)$ with arithmetic modulo three. Their 297 tests at
  strength two all pass. At strength three, `0000`, `0112` and
  `0221` can supply `0011`, and `1011` scores three against two.

These computations test particular word lists. The [Lean proof](../formal/README.md)
gives the general upper bounds, attaining codes and exact criterion for
a forced column.

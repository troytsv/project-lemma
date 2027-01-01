# Check the labelled packings

[Paper 049](../README.md) · 1 January 2027 · v1.0.0 · [Worked example](../GUIDE.md)

Run these two checks from the paper directory containing [Statement.lean](../Statement.lean). Use Python 3.11 or later. Both scripts use only the standard library, need no downloads and write only to the terminal. A failed comparison raises an exception.

~~~sh
python3 -I -B -X utf8 verification/examples.py
python3 -I -B -X utf8 verification/wider.py
~~~

On Windows use the Python launcher.

~~~powershell
py -3 -I -B -X utf8 verification/examples.py
py -3 -I -B -X utf8 verification/wider.py
~~~

| What to check | Evidence |
| --- | --- |
| Eight labels and the order checks on seven and thirteen labels | [examples.py](examples.py) and the corresponding Lean statements |
| Both 334-block packings on 64 labels | [wider.py](wider.py) and the [construction](../GUIDE.md#two-lists-on-64-points) |
| Two abstract families on eleven labels | [Hand calculation](../GUIDE.md#two-steps-on-eleven-labels) in Section 6 |
| General results, the two eight-label lists and the order examples on four, seven and thirteen labels | [Lean proof and replay](../formal/README.md) |

## Read the two lists

For the eight-point example, each digit denotes one label. Both packings begin with `0167 0257 0347 0356 1256 1346 1357 2345 2367 4567`. The program crosses off the four triples of each old block and rejects any second use of a triple. Compare the two printed lists and their remaining triples with the table.

| Last old block | Through 0 | Away from 0 | All legal additions |
| --- | --- | --- | --- |
| `0246` | `012 013 014 015 023 045` | `123 124 127 145 147 247` | `0123 0145 1247` |
| `0124` | `013 015 023 026 045 046` | `123 127 145 147 246 247` | None |

The script tries each of the 70 four-sets directly against the unused triples. For the first list it also checks that the three additions work **together** with the old blocks. If `0123` is already present, only `0145` and `1247` remain. This gives a direct comparison for the answer obtained from Graph 0.

Each graph has six edges because five old blocks contain 0. The script tests every degree-two vertex. With `0246` the choices are 2, 3, 4 and 5, and all pass. With `0124` the choices are 1 through 6, and all fail. In particular `0356` owns the triple `035` needed at vertex 1. The isolated vertex 7 has no pairs to test and would pass if we dropped the degree condition.

The choice of fixed label also matters. In the first packing, nine missing triples contain 1, so the first step cannot use 1 in place of 0.

## Check the exact count

At strength two, each four-set covers six pairs. On seven labels the single old block `0123` leaves 15 pairs. Rounding down would report two blocks missing, although two blocks can cover only 12 pairs.

On thirteen labels the twelve nonzero translates of $\{0,1,3,9\}$ modulo 13 leave exactly six pairs. The script checks all 715 four-sets and recovers precisely the omitted translate.

## Check all 2016 pairs

[wider.py](wider.py) builds each block from its actual labels. For each list it counts the six pairs in every block, rejects any repeated pair and compares the missing pairs with the expected set. The full system covers all $\binom{64}{2}=2016$ pairs. Each 334-block packing covers 2,004.

In the first packing, the missing pairs are all six in $\{0,17,32,48\}$ and all six in $\{4,16,36,56\}$. The exchange replaces the missing pairs $\{0,17\},\{4,16\}$ by $\{0,16\},\{4,17\}$. Here is the expected output.

~~~text
Host 336 blocks. After deletion 334 blocks.
Before exchange, neighbors of 0 [17, 32, 48]
Twisted exchange, 334 blocks, neighbors of 0 [16, 32, 48]
Blocked at 0 by (16, 32) in (1, 16, 32, 51)
Blocked at 4 by (17, 36) in (5, 17, 36, 59)
Untwisted exchange, 334 blocks, neighbors of 0 [16, 32, 48]
Without the twist, restoring both blocks gives 336 blocks.
One missed switch, first repeated pair (0, 33)
~~~

The two `Blocked` lines rule out even one new block. Every pair inside a slot is already covered, so a new block needs one label per slot. Only 0 and 4 in slot $h$ have any free pairs. Each forces three neighbors, and the printed old block uses a pair of them.

The last three lines test two changes to the construction.

* Without the initial twist, 0 has the same three neighbors after the exchange, but now they form a triangle. The script restores $\{0,16,32,48\}$ and $\{4,16,36,56\}$ and checks every pair again.
* With the twist, miss only the switch at $x=(0,0), y=(0,1)$. Keeping $\{0,16,33,49\}$ instead of $\{4,16,33,49\}$ repeats $\{0,33\}$ and $\{0,49\}$. The first of these already occurs in $\{0,21,33,61\}$. The list still has 334 blocks but fails the packing condition.

## Follow the proof

The [statement sheet](../Statement.lean) gives the hypotheses and conclusions for arbitrary finite label sets. The proof keeps each fixed label in the rows. Thus edge `13` in Graph 0 corresponds to row `013` in `EightLabels.two_graphs`. The 64-point and eleven-label examples are separate from the Lean checks. The proof driver runs `examples.py`. Run `wider.py` separately for the 64-point check.

At deficit $t$, the alternative to a single path is to examine every set $I$ of $t-2$ fixed labels with exactly $2\binom{k-t+2}{2}$ uncovered rows through it. Draw a pair outside $I$ exactly when adjoining it to $I$ gives an uncovered row. The edges must partition into two cliques of size $k-t+2$. Isolated vertices are allowed. Under the [stated divisibility and volume assumptions](../GUIDE.md#when-one-link-decides), passing all these tests suffices.

For a short route through the sheet, start with `claim_short_ranks`, `claim_decision` and `claim_packing_path`. Then compare `claim_eight_graphs` and `claim_eight_answers`. The underlying declarations below are in the `SimpleLeave` namespace.

| Question | Where to look |
| --- | --- |
| Which rows are missing, and which old blocks must remain? | `uncovered`, `residual_identity` and `Retains` in `SteinerBridge` |
| Why do divisors through rank $m$ suffice for $m<t$? | `all_widths` in `AllWidths` and `extend_through` in `SteinerBridge` |
| How can one chosen link settle the parent question? | `single_lift` and `single_descent` in `PairSingle` |
| Which endpoint and which paths are valid? | `pair_end` in `PairEnd`, `path_iff` in `PairPath` and `Threshold.steiner_path` in `SteinerThreshold` |
| Why does the test over all required graphs work? | `boundary_iff` in `PairGlobal` for the leave, `steiner_threshold` in `SteinerThreshold` for the packing |
| Where are the two lists and answers? | `EightLabels.three_pass` and `EightLabels.three_fail` in `ThresholdCases`, `EightLabels.two_graphs` and `EightLabels.two_answers` in `PairAnswers` |
| What checks the isolate, rounding and cyclic example? | `PairEndCases.isolate` in `PairEndCases`, `ThresholdFloor.floor_trap` in `ThresholdCases` and `ThirteenLabels.recover_four_set` in `SteinerPlane` |

The eight-label lists use the binary system and the exchange in [Troy Valiyaparampil, Paper 047, v1.0.0](https://github.com/troytsv/project-lemma/blob/small-leaves-v1.0.0/problems/047-small-leaves/GUIDE.md). For the cycle obstruction compare [Kurz, Theorem 2.3(2)](https://hexagonmath.org/pdf/2612.08273v3#page=5). The thirteen-label example uses the classical cyclic projective plane of order three.

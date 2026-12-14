# Checking the interval Chomp counterexample

Read the [proof](PROOF.md) and run `python -B reverse.py` here with Python 3.10 or later and assertions enabled. This check uses only the standard library and [certificate.gz](certificate.gz). It verifies the opening cycle, closes the set of suffix records under every number of inserted column pairs, checks the losing-position recurrence on every final record in the domain and compares all ten rows of the printed table. The final zero in each list of increments means that no new record appeared.

Before reading a word, `reverse.py` checks the ten arrays of 41 tables and their 28,523 rows. State 1 must exist at the start, and stages 15 and 17 must have the same number of input states. Each row has four integer entries. Each entry must index a state of the next table, or be 0 or 1 at the last table.

## Additional checks

Run each script the same way. All inputs are read relative to the script.

| Script | What it checks |
| --- | --- |
| [example39.py](example39.py) | Builds the semigroup by addition and deletes translates as integer sets. Checks all 104,551 legal third moves after 421 and compares the least accepted answer to each of the 420 replies with [replies39.txt](replies39.txt). Also checks every immediate reply at 41 and 43. |
| [physical.py](physical.py) | Repeats the reply test with integer bit sets at 39, 41, 45 and 57. Checks every move at sampled positions from seeded histories. |
| [controls.py](controls.py) | Rejects three damaged classifiers and tests the effect of shortening the left exception or dropping the right wrap. |
| [check.py](check.py) | Reads words from left to right and closes the set of prefix records under the repeated pair. |
| [packed.py](packed.py) | Checks the certificate digest and decodes the stage selectors and 114,092 corresponding 16-bit entries in [Tables.lean](../formal/Tables.lean). The extra rows used by Lean to verify the classifier are outside this comparison. |

After 421, 84, the answer 157 survives by a difference of 73. After 421, 389, exactly 14 of 382 choices lead to label 1, the even numbers 356 through 380 and the number 383. All use the same last transition at $k=9$, table 40, state 1, letter 0. Changing its output to 0 removes every accepted answer while leaving the opening accepted. The example script makes this change in memory and restores the entry.

## How the forward calculation differs

Before a possible attack in row $q$, the forward checker stores six classifier states for the prefix capped at $q+2$, with the cap raised by one on its last zero through five columns. After the attack it uses $q+1$ and treats attacks in the first five columns separately for the wrap. For $q\le k-3$ the original heights are at least $q+3$, so a move there gives the full opening word for that row. The function `openings` checks these separately. The forward and reverse record counts measure different objects.

Codex wrote both directions separately. They share the mathematical encoding and classifier. The direct board tests also use that classifier to label the results of moves. They do not solve the example by independent exhaustive play. Neither a least starting width nor a least winning opening is claimed.

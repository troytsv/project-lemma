# Constructing the candidate automata

From the problem directory run

```text
python -B construction/construct.py
```

Use Python 3.10 or later with assertions enabled. The script uses the
standard library, works in memory and writes no files. It reads the
[certificate](../checks/certificate.gz) only for the final byte comparison.

At each width, fix the first absent playable number \(x\). Every larger
survivor has the form \(x+d\) for a gap \(d\) of the semigroup. A binary
decision diagram records which subsets lose. Exclude illegal subsets and
those with a winning move below \(x\). For each optional place in increasing
order, first solve the branch where it is absent. In the present branch,
playing that place reaches the absent branch with its successors cleared.
Exclude the assignments on which this move wins. Moving \(x\) forward
makes the previous losing sets available as tests for earlier winning moves.

Group the resulting diagrams by \(k=\lfloor x/a\rfloor\) and read them
one column at a time, using the four possible relative heights. Widths 45
and 43 have identical first 17 tables. Working backwards from equal-length
suffixes matches the states before table 17 at width 45 to those before
table 15 at width 43. Use that matching to redirect the output of table 16.
Keep the first 17 tables and the final 24 of width 45.

This procedure proposes the repeating pair. The [reverse check](../checks/reverse.py)
and the [Lean proof](../formal/VERIFICATION.md) establish the losing-position
rule at every required length independently of how the tables were found.

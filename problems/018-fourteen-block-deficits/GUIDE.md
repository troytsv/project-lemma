# When does one more record require a fifteenth machine?

Imagine fourteen machines that can each store 90 records. You may copy a record onto several machines. Every pair of different records must be together on at least one machine. How many different records can you store?

**294 records fit. The 295th forces another machine.** With fifteen machines, every total from 295 to 300 works. In the paper a machine is a *block*, and a record is a *point*.

## Try the calculation

[Problem 001](https://github.com/troytsv/project-lemma/releases/tag/mills-14-v1.0.0) gives an upper bound for fourteen machines. Multiply the capacity by 23, divide by seven and round down. At 90 this gives 295. To see whether the last record fits, divide the capacity by 21. Subtract one from that upper bound if the remainder is 1, 2, 6, 7, 11, 14, 15, 18 or 19. The remainder at 90 is six, so the answer is 294.

Here is the obstruction at 295. The proof gives a budget of $69\times90=6{,}210$. The records use $21\times295=6{,}195$ units before an extra charge for overlaps. Divide $4\times90-295=65$ by three. The remainder is two, so the extra charge is $9\times2=18$. This puts the total three units over budget.

Passing this arithmetic test alone would leave open whether an arrangement exists. [Table 1 in the paper](paper/paper.pdf#page=9) gives one. Start with row six, which places 87 records at capacity 27. Add three copies of row zero with fresh record names. This adds 207 records and 63 slots per machine, bringing the totals to 294 and 90.

## Why do those rows combine?

A record's placement list gives the machines that hold it. Any two lists in the table share a machine, including two copies of the same list. That is why we can add the rows. Adding the 69 records of Colin Barker's arrangement increases capacity by 21 and preserves the remainder.

The harder direction is to show that no arrangement evades the budget. [Problem 017](https://github.com/troytsv/project-lemma/releases/tag/mills-14-extremizers-v1.0.0) identifies Barker's fourteen lists in a system attaining the best fractional ratio. Version 5 finds those lists even in less efficient systems. The proof temporarily allows a fractional number of records on each list to identify the necessary lists. It then returns to the original whole records to count the overlaps. [Section 3](paper/paper.pdf#page=3) explains the charge with one actual placement list.

## Where does the rule apply?

[Version 4](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v4.0.1) left thirteen capacities in doubt. One density argument now handles all thirteen. Lean checks the result from capacity seven onward. Two [published small cases](https://dmgordon.org/papers/hcd.pdf#page=4) establish that the rule also works at six and fails at five. Lean checks that conclusion assuming those two inputs.

For every capacity $k\ge13$, the [first order theorem](formal/Mills018/Completion/Transition.lean) shows exactly when the fifteenth machine becomes necessary. The paper guarantees fifteen suffice up to $\lfloor10k/3\rfloor$. That number is sometimes exceeded. At capacity 24, for example, fifteen machines can hold [81 records](checks/fifteen-blocks.json), one beyond the guarantee.

[Main results](README.md) · [Paper](paper/paper.pdf) · [Verification](formal/VERIFICATION.md)

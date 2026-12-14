# A Counterexample to the Interval Chomp Conjecture

[Paper](paper/paper.pdf) · [Proof and table](checks/PROOF.md) · [Play at 39](checks/replies39.txt) · [Lean statement](formal/SpecSix.lean) · [Verification](formal/VERIFICATION.md)

For **every odd $a\ge39$**, the first player wins Chomp on $\langle a,a+1,\ldots,2a-6\rangle$ by taking $11a-8$. The offset is even and the winning values of $a$ are unbounded. This disproves [García-Marco and Knauer’s Conjecture 8.1](https://www.numdam.org/article/ALCO_2018__1_3_371_0.pdf#page=24).

At $a=39$, start with 421. If the second player chooses 84, answer 157. The difference 73 lies just beyond the last generator 72, in a gap of the semigroup. Figure 1 shows where the same five gaps leave a row of surviving moves.

Each position after the opening is a word over four letters together with its minimum column height. An automaton recognizes the losing positions. The proof checks the game recurrence on all admissible words, including every number of repetitions of a pair of transition tables.

- Run the [right-to-left calculation](checks/README.md) with standard Python. The separate [construction](construction/README.md) recovers the tables from games of two fixed widths.
- The [formal proof](formal/VERIFICATION.md) uses Lean 4.36.0 and its bundled library. It checks the move relation by a separate calculation and proves the negation of the conjecture in the original game with poisoned zero.

[Paper 005](https://troytsv.github.io/project-lemma/papers/005/) treats 22 individual games. The least threshold for the stated opening is undetermined here. [Earlier work](PRIORITY.md) · [Verification record](PUBLICATION.md) · [Statement inventory](Statement.lean)

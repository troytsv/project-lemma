# Verification record for Problem 026

**Version 1.0.0, 13 December 2026.** [Paper](paper/paper.pdf) · [Earlier work](PRIORITY.md) · [Formal verification](formal/VERIFICATION.md)

Theorem 1 gives a winning opening for every odd $a\ge39$ at offset six and disproves Conjecture 8.1. Neither a least threshold nor a classification of all offsets is asserted.

| Check | Evidence |
| --- | --- |
| Game | The [statement](formal/SpecSix.lean) uses generator sums, deletion of translates, poisoned zero and a strategy covering every reply. [LinkSix](formal/LinkSix.lean) relates this to the positive board used in the paper. |
| Finite computation | [Suffix and prefix calculations](checks/README.md) verify the recurrence in opposite directions. Both use the same table. A separate decoder compares its 114,092 entries with the formal data. The [generator](construction/README.md) reproduces the uncompressed certificate. |
| Direct play | At $a=39$ the [integer-set test](checks/example39.py) checks 420 replies and 104,551 legal third moves. These are tests of the classifier on actual boards. Unbounded coverage comes from the recurrence proof. |
| Lean | 101 proof modules, 11,895 declarations, 14 exact statements, 13 rejected alterations and four damaged-data tests. The proof uses only the standard axioms. Lean checks a language subtraction proof independently of the Python calculations. |
| Review | Codex developed and reviewed the argument. Separate same-family readers examined the paper, the recurrence and the specification. Gemini reported an independent examination and a fresh build of the proof. The paper records the roles of the author and AI systems. No human referee report is claimed. |

The [release page](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.0) provides the versioned paper, sources and checksums.

# Verification record for Problem 026

## Version 1.0.4 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.4/interval-chomp-counterexample-v1.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.4/interval-chomp-counterexample-v1.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.3)

Figure 1 identifies the five surviving cells in row 12. Sections 4–6 explain the length threshold, follow the reply 157 through the inverse-image update and give the initial values of the suffix record in Table 1(a). Table 1(b) retains the saturation counts. The closing remarks specify the scope of the certificate. The theorem, Lean proofs and certificate are unchanged from v1.0.3.

## Version 1.0.3 · 14 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.3/interval-chomp-counterexample-v1.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.3/interval-chomp-counterexample-v1.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.2)

Sections 6 and 7 explain how to evaluate the column tests at a repeated stage, how the first zero enters the suffix record and how the verifier checks each record before reporting totals. The [verification guide](checks/README.md) describes the input checks. The statements, certificate, algorithms and Lean proofs are unchanged.

## Version 1.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.2/interval-chomp-counterexample-v1.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.2/interval-chomp-counterexample-v1.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.1)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 14 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/131f1b010a92255e9d0ff1c8777bd8f4b6be4275/problems/026-interval-chomp-counterexample/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49206250947/attempts/1).

## Previous publication record

## Version 1.0.1 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.1/interval-chomp-counterexample-v1.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.1/interval-chomp-counterexample-v1.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.0)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 14 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/131f1b010a92255e9d0ff1c8777bd8f4b6be4275/problems/026-interval-chomp-counterexample/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49206250947/attempts/1).

## Previous publication record

**Version 1.0.0, 13 December 2026.** [Paper](paper/paper.pdf) · [Earlier work](PRIORITY.md) · [Formal verification](formal/VERIFICATION.md)

Theorem 1 gives a winning opening for every odd $a\ge39$ at offset six and disproves Conjecture 8.1. Neither a least threshold nor a classification of all offsets is asserted.

| Check | Evidence |
| --- | --- |
| Game | The [statement](formal/SpecSix.lean) uses generator sums, deletion of translates, poisoned zero and a strategy covering every reply. [LinkSix](formal/LinkSix.lean) relates this to the positive board used in the paper. |
| Finite computation | [Suffix and prefix calculations](checks/README.md) verify the recurrence in opposite directions. Both use the same table. A separate decoder compares its 114,092 entries with the formal data. The [generator](construction/README.md) reproduces the uncompressed certificate. |
| Direct play | At $a=39$ the [integer-set test](checks/example39.py) checks 420 replies and 104,551 legal third moves. These are tests of the classifier on actual boards. Unbounded coverage comes from the recurrence proof. |
| Lean | 101 proof modules, 11,895 declarations, 14 exact statements, 13 rejected alterations and four damaged-data tests. The proof uses only the standard axioms. Lean checks a language subtraction proof independently of the Python calculations. |
| Review | Codex developed and reviewed the argument. Separate same-family readers examined the paper, the recurrence and the specification. Gemini reported an independent examination and a fresh build of the proof. The paper records the roles of the author and AI systems. No human referee report is claimed. |

[Release](https://github.com/troytsv/project-lemma/releases/tag/interval-chomp-counterexample-v1.0.0) · [Article](https://troytsv.github.io/project-lemma/papers/026/) · [Tagged source](https://github.com/troytsv/project-lemma/tree/131f1b010a92255e9d0ff1c8777bd8f4b6be4275/problems/026-interval-chomp-counterexample) · [GitHub verification](https://github.com/troytsv/project-lemma/actions/runs/49206250947/attempts/1)

The Windows and Linux checks agreed on all 246 archived files, the PDF, the theorem statements and the Lean audit. The release uses the Linux source ZIP. [SHA-256 checksums](https://github.com/troytsv/project-lemma/releases/download/interval-chomp-counterexample-v1.0.0/SHA256SUMS.txt) cover the paper and the source archive.

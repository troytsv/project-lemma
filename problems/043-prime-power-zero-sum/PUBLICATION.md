# Verification record for Paper 043

## Version 1.0.0 · 30 December 2026

Troy Valiyaparampil, [Zero sums modulo a prime power that survive modulo its square](paper/paper.pdf). [Citation](CITATION.cff) · [Earlier work](PRIORITY.md)

For every prime power $n=p^a$ and positive integers $a,r$, the least guaranteed length is $2r(n-1)+1$. Every input vector must be nonzero modulo $n$. The sum on the chosen nonempty set of positions must vanish modulo $n$ and survive in at least one coordinate modulo $n^2$. This is the prime-power case of [Question 3.1](https://arxiv.org/pdf/2610.19965v1#page=15).

The four integer theorems in [PPInteger](formal/PPInteger.lean) and [PPLower](formal/PPLower.lean) include the result at every length and the least positive length. The local Lean 4.36.0 replay checked 51 declarations across seven modules, including the specializations in [Paper043](formal/Paper043.lean). The eight theorem types matched the statement sheet and the fully expanded statements. All eight altered types failed the match. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. The [examples](verification/README.md) check the two different maximal choices, nonunit residues and the importance of the selection rule.

The [statement sheet](Statement.lean) gives the four integer claims followed by four auxiliary statements. The [replay guide](formal/README.md) describes how to check the full package including the specialization module. The mathematical checks are distinct from independent peer review.

[Contributions and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

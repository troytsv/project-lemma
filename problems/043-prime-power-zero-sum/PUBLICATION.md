# Verification record for Paper 043

## Version 2.0.0 · 31 December 2026

Troy Valiyaparampil, [Zero sums modulo prime powers with a second test](paper/paper.pdf). [Citation](CITATION.cff) · [Earlier work](PRIORITY.md) · [Contributions](CREDITS.md)

This edition handles two homomorphisms with the first onto a finite product of cyclic groups of orders $p^{a_j}$ for one prime $p$. The length threshold $1+2\sum_j(p^{a_j}-1)$ applies exactly when every element killed by $pB$ is killed by $A$. Separate results cover arbitrary positive second moduli, mixed squares and divisibility prescribed at each position. These extend the first edition on a common prime power.

The [statement sheet](Statement.lean) retains the eight earlier claims. The eleven additional claims include [the positional equivalence](formal/TTPrinted.lean), [the obstruction and sharp threshold](formal/TTMaps.lean) and [the integer reductions](formal/TTInteger.lean). Each [replay](formal/README.md) checks the exact statements, independently expanded types, dependence on the stated proof steps and allowable axioms. The [examples](verification/README.md) are separate calculations, including the change from a finite threshold to no threshold at all.

The local Lean 4.36.0 replay checked 14 proof modules, 19 statement matches, 19 literal comparisons and 29 rejected changes of type. Its 115 local declarations used only `propext`, `Classical.choice` and `Quot.sound`. Rejection as a type match does not imply that an altered statement is false. Gemini Neon and a separate Astra reader assessed the mathematics and presentation. This is an AI-assisted preprint without recorded human peer review.

## Version 1.0.0 · 30 December 2026

Troy Valiyaparampil, [Zero sums modulo a prime power that survive modulo its square](https://github.com/troytsv/project-lemma/releases/download/prime-power-zero-sum-v1.0.0/prime-power-zero-sum-v1.0.0.pdf). [Citation](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/CITATION.cff) · [Release](https://github.com/troytsv/project-lemma/releases/tag/prime-power-zero-sum-v1.0.0) · [Earlier work](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/PRIORITY.md)

For every prime power $n=p^a$ and positive integers $a,r$, the least guaranteed length is $2r(n-1)+1$. Every input vector must be nonzero modulo $n$. The sum on the chosen nonempty set of positions must vanish modulo $n$ and survive in at least one coordinate modulo $n^2$. This is the prime-power case of [Question 3.1](https://arxiv.org/pdf/2610.19965v1#page=15).

The four integer theorems in [PPInteger](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/formal/PPInteger.lean) and [PPLower](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/formal/PPLower.lean) include the result at every length and the least positive length. The [clean Lean 4.36.0 build](https://github.com/troytsv/project-lemma/actions/runs/52826244317/attempts/1) at [653f66c70364](https://github.com/troytsv/project-lemma/commit/653f66c703640ee205f8b44279833186135c1254) checked 51 declarations across seven modules, including the specializations in [Paper043](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/formal/Paper043.lean). The eight theorem types matched the statement sheet and the fully expanded statements. All eight altered types failed the match. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. The [examples](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/verification/README.md) check the two different maximal choices, nonunit residues and the importance of the selection rule.

The [statement sheet](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/Statement.lean) gives the four integer claims followed by four auxiliary statements. The [replay guide](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/formal/README.md) describes how to check the full package including the specialization module. The [statement check on the tag](https://github.com/troytsv/project-lemma/actions/runs/52827258555/attempts/1) passed.

Gemini Neon and a separate Astra reader reviewed the proof and presentation. The revision expands the attribution for the earlier finite case and labels the positions in the example modulo four. This is a preprint. No independent human peer review is recorded.

[Contributions and licenses](https://github.com/troytsv/project-lemma/blob/prime-power-zero-sum-v1.0.0/problems/043-prime-power-zero-sum/CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

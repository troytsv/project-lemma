# Verification record for Problem 025

**Version 1.0.0 candidate, 13 December 2026.** [Paper](paper/paper.pdf) · [Sources and scope](PRIORITY.md) · [Exact statements and replay](formal/VERIFICATION.md)

The claim is the exact maximum length on every rectangle with one side seven or eight, together with an exponential lower bound on the number of distinct optimal visited sets with common ordered endpoints on seven rows. The open path may cross itself and may start and end anywhere.

| Check | Local result |
| --- | --- |
| Conventional review | An independent same-family AI reviewer checked the upper bounds, all 32 starting paths and the repeated insertions. A separate AI reader checked the PDF. The equality case on 8 × 5 omits five isolated squares, since 16 components remain after 10 deletions. |
| Finite evidence | The two physical checkers verify the short boards, all crossing sets and the repeated construction. The direct constructor agrees with successive insertions. A separate PDF-only calculation reconstructs the 1,702 jumps, tests altered data and then compares to the coordinate tables. |
| Lean | All 55 modules compiled locally from source in stages with pinned library caches. Source and object identities were checked between stages. The audit covered 1,761 kernel declarations and ten exact types. All 38 changed types produced the specified rejection. |
| Scope | The exact square counts in earlier sources are credited in the paper. Earlier historical coverage is incomplete. AI review and formal verification are recorded separately from human review. |

The candidate is local. Hosted verification and release have not run for this edition.

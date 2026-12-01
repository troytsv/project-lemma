# What Lean verifies

Lean 4.36.0 checks the main statements and finite examples from source. The release contract gate independently states the required types and audits their transitive axioms. Its allowlist contains `propext`, `Classical.choice`, and `Quot.sound`. Finite computations use kernel reduction. [Theorem contracts](theorem-contracts.json) · [Manuscript](../paper/paper.pdf)

| Manuscript claim | Formal endpoint and scope |
| --- | --- |
| Single five-cycle exclusion | `Design13.finite_point_exclusion` quantifies over an arbitrary finite type with 13 points, its family of distinct six-sets, and every permutation that is a single cycle with support size five. The hypotheses include precisely six blocks through every four-set and invariance under the permutation. |
| Five-set incidence restriction | `Design13.Links.six_meeting_rows` quantifies over every such design and every five-set. It counts at least six disjoint four-sets for which every incident block meets the five-set. `eight_sharp` gives an equality example in the auxiliary eight-point problem. |
| Intersection parity | `Design13.HostParity.even_physical_hosts` proves even intersection with each of two explicit 858-block families for any exact design. `even_cyclic_hosts` gives even counts of the corresponding block orbits whenever the design is cyclic. The certificate is checked on every physical six-set. |
| Sharp positive cyclic error | `Design13.Cyclic.sharp_physical` ranges over arbitrary translation-invariant choices of 286 physical six-subsets. It proves existence at error six and the matching lower bound for every choice of positive error. The independent specification defines multiplicity by direct containment and sums the squared absolute differences at canonical four-orbit representatives. [Specification](CyclicSpec.lean) |
| Attaining family | `NearDesign13` checks the simplicity and block sizes of the 22 developed starters, then counts every triple and every four-set directly. `PhysicalSharp.lean` connects the selected physical family to those starters. [Witness](NearDesign.lean) |

The five-cycle proof verifies the completion list for each four-subset, reduces the invariant incidence equations, and transfers the contradiction through a relabeling. The five-set proof counts disjoint blocks and uses an exhaustive bound on the eight-point complement. The cyclic proof derives the integer and modulo-three incidence identities, proves the finite pair-sum check sound, and rules out all positive errors below six. Zero remains an allowed value. Independent Python programs use ordinary subsets and complete enumeration. Their results and the formal proofs can be replayed separately.

## Reproduce the results

Run the following commands in the investigation directory. The source ZIP contains the same directory structure, including the repository contract gate. Python 3.10 or later suffices for the counting programs.

```sh
python3 -B checks/check_single_cycle.py
python3 -B checks/check_five_set_links.py
python3 -B checks/check_cyclic.py
python3 -B checks/check_host_parity.py
cd formal
lake exe cache get Mathlib.Tactic Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Data.Fintype.Powerset Mathlib.Data.Finset.Powerset Mathlib.GroupTheory.Perm.Cycle.Type Mathlib.GroupTheory.Perm.List Mathlib.Data.Fintype.EquivFin
lake env python3 -B replay.py
```

The Lean toolchain and Lake manifest in this directory pin the dependencies. The workflow compares each upstream checkout with the manifest. The replay creates a fresh directory for local proof objects, builds with warnings treated as errors, and runs the exact-type and axiom checks. The larger finite checks are split across declarations so the kernel can release its working memory between batches. The paper can also be rebuilt in its own directory with LaTeX, BibTeX and two further LaTeX passes. [Hosted workflow](../../../.github/workflows/simple-four-design.yml)

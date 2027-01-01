# Verification record for Paper 050

## Version 1.0.0 · 1 January 2027

[Paper](paper/paper.pdf) · [Worked examples](GUIDE.md) · [Earlier work](PRIORITY.md) · [Credits](CREDITS.md) · [Reproduction instructions](formal/README.md)

**Theorem 1 gives $C(25,9,6)\ge 2213$.** Let $S$ have 25 points and let $I$ be a finite set of active identifiers. For every $i\in I$, the block $A(i)$ must be a nine-subset of $S$. Every six-subset of $S$ must lie in some $A(i)$ **with $i\in I$**. Then $|I|\ge 2213$. Different identifiers may name the same block. Values outside $I$ are unrestricted. The proof leaves open whether 2,213 blocks suffice.

The [statement](Statement.lean) has one [contract](formal/theorem-contracts.json), `indexed-cover`. Its proof `Paper050.indexed_cover` applies [`Assembly2213.covering_2213`](formal/FinalCover.lean#L12439) with both types in Lean's lowest universe. A [second check](formal/audit/Cover2213Check.lean.in) compares the original theorem with an independently written statement at two arbitrary universe levels. Only the point type needs decidable equality.

### Checking the witnesses

The [client](formal/audit/Cover2213Client.lean.in) checks four applications. Two use the general and specialized types. One uses numbered rows. The fourth applies the theorem to a cover with repeated blocks. Changing one active image in that cover leaves just the six-set of labels 0 through 5 uncovered. The active set stays fixed, all blocks still have size nine and two distinct identifiers still name the same block.

The type check detects five separate changes to the statement. These lower the bound to 2,212, require distinct images, require nine-subsets even at inactive identifiers, allow inactive witnesses or assume the local inequality. A different type can still state a true result.

Allowing inactive witnesses makes the assertion **false**, as Lean proves in `outsideFalse`. Take the points 0 through 24 and set $I=\varnothing$. Use all finite sets of natural numbers as identifiers and let each name itself. Every six-set now has a witness, yet the active count is zero.

### How the proof closes

| Paper | Corresponding Lean argument |
| --- | --- |
| Section 2 | [Normalization](formal/FinalCover.lean#L129) keeps one copy of each active image and pads a putative smaller cover to 2,212 distinct blocks. |
| Sections 3–4 | [The scaled identity (G)](formal/FinalCover.lean#L605) gives a negative total. The three squares cover the corrections in (L), and coverage makes the remainder nonnegative. |
| Section 5, Lemma 2 | [The local argument](formal/FinalCover.lean#L12052) proves (L). Individual links can contribute negatively, but the corrected sum over five-sets is nonnegative. After [reordering the incidence sum](formal/FinalCover.lean#L12376), (L) and the square estimates force the total in (G) to be at least zero, a contradiction. |

Section 5.4 gives piecewise linear estimates by hand. Lean uses removal and two-step walks to check a [recursive table](formal/FinalCover.lean#L3346) of upper bounds on ordered pairs sharing a triple. It proves that [both copies agree](formal/FinalCover.lean#L11583) and checks the finite ranges used to pay the local charges.

Two [companion calculations](verification/README.md) run separately from the proof.

* The [walk calculation](verification/README.md#check-the-walk-bounds) reconstructs all 1,206 cells of each copy and checks 1,139 recursive steps per copy. At 15 members and a cap of 11 on triple multiplicity, changing 138 to 139 in both copies preserves agreement but fails the evenness check.
* The [five-request example](verification/README.md#check-the-five-requests) reconstructs the cover in Table 4. Dividing each half-request between the named pair overloads label 6 by 39,100. Sharing across the whole class gives exactly 195,500 per label. This example tests the transfer rule alone.

### Local replay

Lean 4.36.0 rebuilt the four proof modules. Each module [owns](formal/audit/CoverOwners.lean.in) the local kernel declarations it defines. The last column counts the declarations reached by following dependencies from `Assembly2213.covering_2213`, including the theorem itself. The specialization on the statement sheet points to that theorem and falls outside this count.

| Module | Owned | Reached |
| --- | ---: | ---: |
| [CoverFaces](formal/CoverFaces.lean) | 6 | 6 |
| [JohnsonSquares](formal/JohnsonSquares.lean) | 23 | 19 |
| [FaceKernels](formal/FaceKernels.lean) | 17 | 8 |
| [FinalCover](formal/FinalCover.lean) | 2,232 | 1,996 |
| **Total** | **2,278** | **2,029** |

The [dependency check](formal/evidence.py) follows both the conditional reduction and the proof of (L). Removing the reference to `all_local_paid` from the dependency graph leaves the reduction reachable and cuts off the proof of (L). The 280 [named axiom reports](formal/audit/expected-axioms.txt) supplement the audit of all 2,278 declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [kernel replay](formal/audit/CoverReplay.lean.in) starts with the four [listed Mathlib imports](formal/sources.json) at trust level zero. It reads the local objects as data and checks that Lean regenerates every local declaration. An already imported theorem such as `Nat.add_comm` passes a lookup but contributes no new declaration. The replay trusts Lean and the upstream libraries. It checks revisions and import locations without rebuilding those libraries.

To repeat the proof, follow [Reproducing the proof](formal/README.md#reproducing-the-proof) through the `--output` step. A complete run prints `PASS 050` and the SHA-256 of its own `receipt.json`.

### Review and reproduction

Gemini Neon and a separate Astra reader reviewed the mathematics and the rendered pages. The Astra reader also checked the edited print. This AI-assisted preprint has no recorded human peer review.

The [verification workflow](../../.github/workflows/cover-25-9-6.yml) checks the statement and examples, rebuilds the manuscript and runs the Lean audit on the source archive. The archive reader binds the three jobs and their files to one revision and one attempt.

The [clean build and theorem checks](https://github.com/troytsv/project-lemma/actions/runs/53087368838/attempts/1) and [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/53087368709/attempts/1) passed on the [released revision](https://github.com/troytsv/project-lemma/commit/8a51bc73e7bc54f950251874884c58f106e8a967). The [release](https://github.com/troytsv/project-lemma/releases/tag/cover-25-9-6-v1.0.0) includes the twenty-two-page PDF, sources and checksums. The PDF has SHA-256 `2a88175b27f3a7fd82677aa42e857b894a014425e08239ff94e7b14bd904fc2c`.

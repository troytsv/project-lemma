# Verification record for Problem 038

## Version 1.0.0 · 27 December 2026

Troy Valiyaparampil, [Four prescribed translates of a progression-free set](paper/paper.pdf). Project Lemma 038, preprint. [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Earlier work](PRIORITY.md)

The extremal example has four rows and four shifts. In the group of order nine used in the paper, the cross plus the square gives eight sums, each twice. The square plus itself gives nine. The theorem determines when equality holds in any abelian group and gives a test for the largest family of rows attaining it.

### Where to check a claim

[Statement.lean](Statement.lean) lists the 67 main propositions at universe level zero. The [proof guide](formal/README.md) describes the separate checks at arbitrary universe levels. The abelian group may be infinite. The finite sets $S$ and $T$ must each satisfy [Free](formal/AbelianRows.lean#L21), meaning that $x+z=2y$ forces $x=y=z$ even when $x=z$.

Write $n=\lvert S\rvert$, $B=\lvert S+T\rvert$ and $\Delta=B-2n$. Let $m_1$ count [sums represented once](formal/RecPass.lean#L12) in $S\times T$. A [square](formal/FourShape.lean#L10) is a translate of $\{0,a,b,a+b\}$ with independent directions of order three. An equality subset $U\subseteq S$ satisfies $|U+T|=2|U|$.

| Claim | Lean proof |
| --- | --- |
| Theorem 1, $B\ge 2n$. Choose two sums per row, all distinct, using any three shifts. | [sum_bound](formal/AbelianBound.lean#L90) and [two_representatives](formal/AbelianPacking.lean#L13) |
| Lemma 4, excess for three shifts. Lean counts components satisfying the deletion test. The paper relates this to trees and cycles. | [connected_excess](formal/AbelianConnected.lean#L77) and [tree_count](formal/AbelianParts.lean#L119) |
| Theorem 2, four shifts. Equality holds exactly when $m_1=0$. Each sum then occurs twice. Empty $S$ always gives equality. | [no_singletons](formal/RecMain.lean#L79), [pair_count](formal/FourEquality.lean#L47) and [empty_board](formal/RecBoundary.lean#L27) |
| Theorem 2, nonempty $S$. Equality means a square and one cross per occupied coset of $\langle a,b\rangle$. These cosets form a progression-free set in the quotient. Centres can be chosen independently. | [physical_equality](formal/FourEquality.lean#L62), [actual_quotient](formal/FourQuotient.lean#L50) and [choose_centers](formal/FourFibres.lean#L61) |
| Theorem 3, at least four shifts. The greatest equality subset $R$ contains every equality subset. It is empty off a square. On a square it is the union of all complete crosses in $S$. The quotient condition applies to $R$. | [greatest](formal/JointStability.lean#L27), [only_empty](formal/JointGap.lean#L56) and [on_plane](formal/JointStability.lean#L12) |
| Proposition 10 and recovery. Test for a square first. On a square, delete in one round every row with a unique sum in the original array. Otherwise return the empty set. | [test_correct](formal/RecRecover.lean#L16), [square_pass](formal/RecMain.lean#L27) and [recovery](formal/RecRecover.lean#L33) |

The preliminary [gap](formal/JointGap.lean#L25) is $n\le24\Delta$ outside the square. For exactly four nonsquare shifts, [outside](formal/RecMain.lean#L17) and [singleton_bound](formal/RecMain.lean#L12) give $n\le5m_1\le20\Delta$, hence $20B\ge41n$. For [five or more](formal/JointGap.lean#L19), $n\le7\Delta$, hence $7B\ge15n$. Thus $20\Delta<n$ forces a square and nonempty $R$ for [at least four shifts](formal/RecMain.lean#L67). The test $5m_1<n$ requires [exactly four](formal/RecMain.lean#L48).

On a square, $|S\setminus R|\le m_1\le4\Delta$. In the [first row of Table 3](formal/RecSharp.lean#L88), $n=24$, $B=49$, $\Delta=1$, $m_1=4$ and $|R|=20$. This [family](formal/RecSharp.lean#L41) proves sharpness of both deletion bounds. The [21-row comparison](checks/README.md), worked in the paper, passes only $5m_1<n$.

For Lemma 4 the [connected case](formal/AbelianClaims.lean#L19) gives either $2r+1$ or $2r$ sums for $r$ rows. The incidence graph has $3r$ edges and $r$ vertices on the row side. The usual count of edges and vertices in a connected graph gives a tree in the first case and exactly one cycle in the second. This graph interpretation is a deduction in the paper. The [worked examples](checks/README.md) can be checked separately. The proposed bound $4B\ge9n$ in the integers remains open here.

### Reproduction

Extract the full [source archive](https://github.com/troytsv/project-lemma/releases/tag/four-prescribed-translates-v1.0.0), including the shared checkers in `tools/`. Use Python 3.10 or later. From the extracted root, the first commands check the examples and the source inventory without invoking Lean.

```sh
cd problems/038-four-prescribed-translates
python3 -I -B -X utf8 checks/four.py
python3 -I -B -X utf8 verification/receipt_controls.py --reader
cd formal
python3 -I -B -X utf8 replay.py --sources
```

For the proof, use Git, Lean 4.36.0 and Lake. In the same `formal` directory on Linux, obtain the [pinned dependencies](formal/lake-manifest.json) and run the checks. Choose an unused output directory.

```sh
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 -u replay.py --output ../proof-run
```

### What the full audit tests

* The [driver](formal/replay.py) rebuilds the upstream Hall module, then the 95 proof modules. It audits 1,425 declaration entries, covering 1,423 distinct names. The [proof guide](formal/README.md#coverage) explains the repeated generated name. The only permitted axioms are propositional extensionality, choice and quotient soundness.
* The [main inventory](formal/theorem-contracts.json) gives 67 exact types checked against the named proofs and the statement sheet. The [coset](formal/checks/fibres/spec.json) and [deletion](formal/checks/deletion/spec.json) inventories add 23 and 21 types respectively. The [proof map](formal/proof-map.json) pins all three inventories by SHA-256. The driver makes 46 comparisons at arbitrary universe levels in the seven `EveryLevel` files and 35 more in the coset and deletion inventories. These 81 comparisons cover 79 distinct declaration names. `AbelianFour.occupied_iff` and `AbelianFour.choose_centers` occur in both groups.

  **Correction, 27 December 2026.** The verification note packaged with v1.0.0 counted the 81 comparisons as distinct targets among the 111. The counts above distinguish the level-zero statements from the underlying declarations. The paper and proof are unchanged.
* The driver requires rejection of 339 changed statements (269 main and 70 additional) and two further tests interchanging the five-shift claims. These tests check that the comparison detects the changes. They need no assumption that the altered mathematical assertions are false.

The [workflow](../../.github/workflows/four-prescribed-translates.yml) builds the manuscript and runs the proof from the release ZIP. The [archive check](verification/audit_exact_archive.py) compares the archive to the Git revision and the proof report to the source files. [Receipt tests](verification/receipt_controls.py) check that altered records fail. The 16-page PDF has SHA-256 digest `c0c83b67666de30f54f29e408776c50d707d48136c3951b836e9f41cb68bcddf`.

### Contributions and review

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs, wrote the Lean formalization and checking programs, ran the checks and drafted the paper. Separate AI readers from the same model family examined the arguments, examples, statement coverage and verification procedure. Gemini Neon reviewed an earlier version for mathematics and presentation. No independent human mathematical review or journal peer review is recorded.

[Project AI disclosure](../../AI_DISCLOSURE.md) · [Licensing](../../LICENSING.md)

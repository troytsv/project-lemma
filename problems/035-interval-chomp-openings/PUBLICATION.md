# Verification record for Problem 035

## Version 1.0.0 · 27 December 2026

Troy Valiyaparampil, [Winning Openings for Chomp on Interval-Generated Numerical Semigroups](paper/paper.pdf). Project Lemma 035, preprint. [Citation](CITATION.cff) · [Reader’s guide](README.md) · [Prior work](PRIORITY.md)

Theorem 1 concerns the original Chomp game on all nonnegative sums of the integers in $[a,2a-c]$. It assumes $1\le c<a$ and $4c\le a+3$. The sharpness claim applies separately at $a=4c-4$ for every even $c\ge6$. The distinction matters at offset ten. The even column gives two winning moves at 38, while 36 has none.

### Where to check a claim

[Statement.lean](Statement.lean) collects the propositions. The [inventory](formal/theorem-contracts.json) gives each identifier, theorem name and exact type. The following are entry points to the 82 checked statements.

| Question | Identifiers |
| --- | --- |
| What is a legal move? Why can one delete the poison from the playable board? | `sum-model`, `interval-elements`, `positive-move`, `positive-loss-tree`, `positive-board` |
| Which first moves win? When is the conjecture correct? | `all-offsets`, `poisoned-classification`, `sharp-thresholds`, `large-offset-winners`, `conjecture` |
| How do the odd and even cases differ? | `offset-six`, `six-opening`, `odd-offsets`, `even-multiplicity`, `odd-multiplicity`, `preceding-odd-multiplicity`, `preceding-endpoints` |
| When do fixed replies suffice? | `fixed-opening`, `fixed-initial`, `fixed-strategy`, `fixed-inverse`, `order-pairs`, `order-layers`, `order-two-rounds`, `response-layers`, `response-rounds` |
| How are translated positions compared? | `exit-recurrence`, `finite-projection`, `opening-projection`, `strip-removal`, `strip-openings`, `double-cut`, `odd-stages`, `odd-translation`, `odd-exclusions`, `even-tests` |
| What certifies the cuts in Table 4? | `four-odd-cut`, `four-even-cut`, `five-cuts`, `seven-cut`, `nine-cut`, `larger-odd-cut`, `eight-cut`, `eight-at-twenty-nine`, `six-boundary-cut`, `larger-even-boundary-cut`, `larger-even-boundary-loss`, `ray-translation`, `odd-ray-cut`, `even-ray-cut`, `ray-neighbours` |
| How far must one search? How many first moves cover a range of offsets? | `search-bounds`, `attained-bounds`, `common-list`, `common-list-example`, `common-list-minima` |

The general pairing and minimal-layer assertions are in [PosetReplies.lean](formal/PosetReplies.lean), which also gives their connection with the game. The additional `interval-lengths` check concerns finite consecutive boards and the criterion for a silent cut on the ray. The main theorem quantifies over every legal opening on the infinite board.

### Reproduction

Extract the complete source ZIP for `interval-chomp-openings-v1.0.0`. Install 64-bit Python 3.11 or later, Lean 4.36.0 and a C11 compiler. From `problems/035-interval-chomp-openings` run

```sh
python3 -B verification/examples.py
(cd formal && python3 -u -B replay.py --jobs 3)
```

The [numerical checks](verification/README.md) use sums and deleted translates. At $(37,10)$ they count 2,140 attacks and 14,922 winning replies across all four winning openings. They also check the list sizes four and eight at 77 and 78.

The [proof driver](formal/replay.py) checks the contents of each bundle, expands 6,397 Lean sources, and builds into a new directory. Their combined source size is 816,061,662 bytes. The larger 1,407 files are stored as source text in 13 XZ streams. The [inventory](formal/sources.json) records lengths, hashes, imports and report counts. There are no compiled proof objects in the archive. Allow hours for a full run. The [companion guide](formal/README.md) explains the resource requirements.

In `formal/`, `python3 -B replay.py --check` checks the inputs without compiling. For a shorter proof check, `python3 -B replay.py --scope Fixed` rebuilds 21 modules and compares 21 statements about fixed responses and the game model. This subset does not check the opening table.

### What the full audit tests

The referee compares the declaration inventory with the import closures and checks the 82 exact types against the statement file. The allowed axioms are propositional extensionality, choice and quotient soundness. The test suite changes all 82 statements, adds a separate change admitting the preceding odd size and tests 125 changes at six entry modules. Each of these 208 comparisons has to fail at its intended check. A compiler error elsewhere does not count as a rejection.

The [workflow](../../.github/workflows/interval-chomp-openings.yml) separates the example calculations, typesetting and clean Lean build. [Three jobs](formal/README.md#hosted-verification) build the proof from the same ZIP. The last job checks both earlier groups and audits the complete proof. The [archive checker](verification/audit_exact_archive.py) compares Git and ZIP contents, decodes the source bundles separately and matches the names, hashes and declaration counts of the compiled modules. Its receipt identifies the exact source ZIP. The 13-page PDF has SHA-256 digest `855ff1967159e0ca9270483ca129dd73f7a1ce6329348c48a73fe6321226010d`.

### Contributions and review

Troy Valiyaparampil directed the research and set the verification standards. OpenAI Codex developed the proofs and formalization, wrote the checking programs, ran the checks and drafted the article. Gemini and Claude contributed mathematical proposals and checks. Separate AI readers in the same model family examined the arguments, original game examples, statement boundaries and source archive. Gemini Neon reviewed the mathematics, exposition and page layout. No independent human mathematical review or journal peer review is recorded.

[Project AI disclosure](../../AI_DISCLOSURE.md) · [Licensing](../../LICENSING.md)

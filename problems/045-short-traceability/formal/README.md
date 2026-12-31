# Checking the two short lengths

Start with [the statements](../Statement.lean) and [the word model](TraceWords.lean).
The 35 named propositions are listed in [the theorem inventory](theorem-contracts.json).
The namespace is `ShortTrace`.

A word is a function from the ordered positions `Fin n` to the letters `Fin q`.
A code and a coalition list their words without duplicates. For each descendant
and each outsider, `Traces` requires a parent with **strictly more** matches.
The winning parent may depend on the outsider. An outsider tied for first
place defeats tracing. A mark means the letter recurs in that same column
in a different row.

## Reproduce the checks

Keep the directory layout of the source archive, including the four Python
scripts under `tools/skills/project-lemma-publication/scripts`. Use Python
3.11 or later with its standard library. For the proof, put Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) on the path or pass
`--lean` followed by the executable path. The proof uses Lean's bundled
`Init`. The checking programs also use the bundled Lean libraries.
There are no additional packages to build.

From the root of the source archive, run the following in a POSIX shell.

```sh
cd problems/045-short-traceability/formal
python3 -I -B -X utf8 replay.py --sources
python3 -I -B -X utf8 ../verification/examples.py
work=$(mktemp -d)
python3 -I -B -X utf8 -u replay.py --output "$work/proof"
```

The first command after `cd` checks the source inventory and regenerates
the statement text in memory. It checks ordered imports, file hashes,
the names and order of the claims, and the substitutions used in the
negative tests. The second checks [actual words](../verification/README.md).
Only the last command runs Lean. It requires a fresh output directory
outside the problem and creates it for you. Omit `--output` for a temporary
run whose files are removed on exit.

A successful full run ends with

```text
PASS 045 | 17 modules | 35 contracts | 35 alterations | 13 direct rejections
```

Keep `$work/proof/receipt.json` with the logs. It records the Lean version
and flags, source and object hashes, contract names, declaration counts
and log hashes. The driver uses one thread, treats warnings as errors and
rechecks the input and object inventories at the end.

## Match the proof to the paper

| Paper | Where to look |
| --- | --- |
| Theorem 1 and Lemma 4 | [TraceGrowth](TraceGrowth.lean) bounds the marks. [TraceSufficient](TraceSufficient.lean) gives both sufficient conditions. [TraceShape](TraceShape.lean) proves `firstShape` and `secondShape`. |
| Prescribed letters and Lemma 5 | [TracePrescription](TracePrescription.lean) completes a descendant. [TraceTwins](TraceTwins.lean) and [TraceShape](TraceShape.lean) handle a twice-marked row. [TracePaper](TracePaper.lean) states the private-hit test and the combined conclusion in `Paper.private_hits` and `Paper.double`. |
| Theorem 2 | [TraceCounts](TraceCounts.lean) counts private entries and constructs the groups. [TraceMaxima](TraceMaxima.lean) supplies both directions of the shape theorems. Each `Optimum` pairs an upper bound with an attaining code. |
| Corollary 3 | [TraceCutoff](TraceCutoff.lean) defines `Largest` by comparison with every admissible competitor. [TraceFinal](TraceFinal.lean) applies the two longer-length maxima. `Paper.remainder` gives the quotient and remainder test in the paper's notation. |
| Table 1 and examples | [TraceBoundary](TraceBoundary.lean), [TraceShapeCases](TraceShapeCases.lean), [TracePhysical](TracePhysical.lean), [TraceRows](TraceRows.lean), [TraceFan](TraceFan.lean) and [TraceTernary](TraceTernary.lean) give the scores, sizes and counterexamples. |

The shape equivalences assume a repeated letter in every column. The
sufficient directions work without that premise. The size bounds have
no column premise apart from the explicit restriction in
`noConstantMaximum`. They apply at length $t+1$ for $t\ge2$ and length
$t+2$ for $t\ge3$. They allow $q=1$ except in the optimum with no
constant column, which requires $q\ge2$.

For the limiting statement, `Paper.error_bound` proves the integer form of
$0\le 1+1/t-D_t(q)/q\le 2/q$. For each positive integer $r$,
`Paper.rate` bounds this gap strictly below $1/r$ when $q>2r$.
Combining this estimate with Theorem 2 gives the asserted limit for the
two lengths. The formal statements use natural numbers throughout.

## What the full run checks

[replay.py](replay.py) builds the modules in [source order](sources.json)
with an empty object directory. The [kernel check](audit/Kernel.lean.in)
starts with `Init`, follows dependencies from the named theorems and
replays the resulting declarations. Every proof module must contribute.
The shared referee separately inspects all declarations in the 17 modules,
including ones outside this dependency set. The only allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The exact-type checks compare each theorem with its listed proposition
and with the corresponding definition in the statement sheet. The
[alterations](alterations.json) change one part of each proposition.
Each comparison must fail at the named theorem. Even a true variant
can be a different statement.

The files in [audit](audit/) are separate test programs.
[TraceRead](audit/TraceRead.lean.in) redefines scoring, tracing and
optimality directly on ordered words. [TraceShapeGate](audit/TraceShapeGate.lean.in)
checks both shapes. [TraceProbe](audit/TraceProbe.lean.in) checks prescribed
letters. [TraceLists](audit/TraceLists.lean.in) reads the individual digits
and marks. [TraceWrong](audit/TraceWrong.lean.in) must produce precisely
the 13 designated type mismatches. A syntax error or a missing comparison
cannot substitute for a rejection.

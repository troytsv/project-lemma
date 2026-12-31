# Checking the Watson partitions

Start with [Statement.lean](../Statement.lean) for the propositions. The proofs use Lean 4.36.0 and its bundled `Init` library. The independent readers additionally use Lean's own inspection and replay modules. No Mathlib checkout, package build or precomputed Lean objects are needed.

## Reproduce the checks

Use Python 3.11 or newer and the toolchain in [lean-toolchain](lean-toolchain). Keep the repository layout, including `tools/skills/project-lemma-publication/scripts`. From the extracted repository root, run the following in a POSIX shell.

```sh
cd problems/044-watson-fourth-power/formal
python3 -I -B -X utf8 replay.py --sources
work=$(mktemp -d)
python3 -I -B -X utf8 -u replay.py --output "$work/proof"
```

On Windows use `py -3` for Python and give `--output` a new directory outside the problem folder. Use `--lean` to specify the Lean executable. Without `--output` the driver runs in temporary storage. The source-only check performs no compilation.

The full run builds the eleven proof modules in order with one Lean worker, asynchronous elaboration disabled and warnings treated as errors. It writes logs and a final `receipt.json` to the requested directory. The [cell checks](../verification/README.md) run separately.

## What the statements say

A row is a word in `0,1,2,3,*`, with `*` encoded by 4. Columns use the pairs `01,02,03,12,13,23` in that order. Read [WatsonRect](WatsonRect.lean) for the matrix, `Partition` and `Factors`. A partition hits each one exactly once and never hits a zero. The two factors have Boolean entries, and the product uses ordinary natural-number sums. Empty labels are permitted. [WatsonResults](WatsonResults.lean) gives the equivalence for every length and number of labels.

| Question | Where to read |
| --- | --- |
| How do 609 labels suffice at four, and why is there a strict saving for every \(k\ge4\)? | [WatsonRect](WatsonRect.lean), `fourth` and `from_four`, with the printed-entry check in [WatsonClient](WatsonClient.lean). |
| Can several groups of four be used? | [WatsonTensor](WatsonTensor.lean), `grouped` and `grouped_factors`, give \(609^q5^r\) labels at \(4q+r\) for arbitrary natural \(q,r\). |
| How many centers can be omitted at four? | [WatsonStars](WatsonStars.lean) proves safety and the sharp 16-word bound under the local edge condition. [WatsonOdd](WatsonOdd.lean) identifies the eight words omitted by fixed odd parity. |
| How does a restriction on rows become a lower bound? | [WatsonBoxes](WatsonBoxes.lean) derives signs from alternating choices in actual columns. [WatsonTagged](WatsonTagged.lean) bounds the number of distinct words with those signs by \(2^k\). [WatsonFull](WatsonFull.lean) derives the choices from a partition and proves `lower` and `attain`. |
| Which rectangles are allowed in that minimum? | [WatsonAllowed](WatsonAllowed.lean) states the rule on arbitrary row and column sets and shows how empty labels can be recoded. `minimum_price` uses the subtraction order in the paper. |
| How is the bound beaten at five? | [WatsonFifth](WatsonFifth.lean) gives a second construction at four and uses suffixes to obtain 2,821 labels at five. |

For \(k\ge2\) the full-star minimum is \(5^k-k4^{k-1}+4^k-2^k\). The restriction applies to each nonempty product. Its rows consist of a singleton with zero or at least two wildcards, or all single erasures of a word with the option of including that word itself. A center may be split across labels. The exact values 609 and 2,837 concern this class. The 2,821 construction groups some rows with two wildcards and lies outside the class. There is no unrestricted optimality claim at either length.

The statement `WatsonResults.first_failure` takes the lower bounds at lengths one and two as hypotheses. The separate results of Watson and Nishida supply those inputs in the paper. This replay does not verify the external square computation or decide the cube.

## What the replay checks

[The input inventory](sources.json) fixes source bytes, imports, clients, tests and the entry scripts. [The contracts](theorem-contracts.json) list 50 theorems. The driver replays their dependency closure into a kernel environment starting at `Init`. The repository referee checks the linked statements and audits every local proof declaration. Transitive axioms may use only `propext`, `Classical.choice` and `Quot.sound`.

The [combined client](audit/ResultTargets.lean.in) reads the matrix in both orientations and connects the literal restrictions to the factorization. Separate clients keep their own specifications. The readers inspect declaration ownership, raw types, defining terms and both directions of definitional equality. Where separately elaborated expressions have different auxiliary names, the readers check the corresponding auxiliary declarations before aligning the specified occurrences. For example, [the full-star reader](audit/FullReader2.lean.in) checks the generated matchers and binder names separately. The driver checks its six-module inventory against the joint one.

The driver rejects 50 changed types and 57 direct attempts to use proofs at changed types. For `product-four` the type comparison changes 609 labels to 608. This tests the signature only. It makes no claim about the existence of a 608-label factorization. The other 49 changes come directly from [the alteration list](alterations.json).

[The operation test](audit/Operation.lean.in) also checks the original change from multiplication to addition. It compares the two operations with a variable number of labels, then proves that the exact additive proposition fails at 609. For any number of labels, adding row and column terms forces equal diagonal and off-diagonal sums in every two-by-two submatrix. The constant words on rows 0 and 1 and columns 1 and 3 give the identity matrix, with sums 2 and 0. This avoids expanding 609 terms to detect the wrong operation.

Diagnostics must identify the planned comparisons or assignment sites. Warnings, timeouts and unexpected failures do not count as successful rejections.

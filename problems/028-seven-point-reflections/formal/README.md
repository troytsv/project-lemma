# Proof and reproduction guide

Use the entire source archive so that the shared audit scripts remain alongside `problems/`. The [paper](../paper/paper.pdf) and [reader guide](../README.md) introduce the results. The [31 propositions](../Statement.lean) use finite sets of integers. The test for progressions says that $x+z=2y$ forces $x=y$ and therefore $z=y$. The score is the size of the image of the **whole** Cartesian square. Both factors use the erased set. An affine copy allows any integral translation and either sign of the nonzero integer step.

## Reproduce the calculations

Run the following in `problems/028-seven-point-reflections/` with Python 3.10 or newer and assertions enabled. The first command uses the standard library. The PDF test uses pypdf 6.21.4 and pypdfium2 5.13.0.

```sh
python3 -B checks/check.py
python3 -B paper/readback.py
```

* [classify.py](../checks/classify.py) runs Algorithm 1 at 36. It regenerates [shapes.txt](../checks/shapes.txt). Each row contains the score, the seven normalized labels and their seven erasure counts in the same order. The file covers $s\le36$ **and** $E\ge2$, using the excess $E$ from (2).
* [verify.py](../checks/verify.py) reaches the same 138 shapes independently of that program. A repeated length gives a parallelogram. The excess can come from a triple use of a length, doubled occurrences of two different repeated lengths, or two uses each of a length and its double. Two distinct parallelograms on seven labels share one or two vertices. With three in common, two different completions have a midpoint among those three vertices. With two in common their shared pair is a side or diagonal of each. The verifier tries these cases, projects with the last available pivot and counts each loss by intersecting the supports of all representations. It compares all 966 erasures and rejects a missing shape and a changed score.
* [frontier.py](../checks/frontier.py) checks the examples in Table 5, the exceptional upper bound at 38 and the arithmetic in Table 2. For the one-point minority it tests the five graph types on p. 6. For the other cases it checks the three lists in (6) and runs Algorithm 1 at 38.
* [kernel.py](../checks/kernel.py) and [build_caps.py](../checks/build_caps.py) reconstruct 22 and 78 generated proof files in memory and compare them byte for byte. These scripts propose reductions. Each proposal has to pass the Lean checks below. Intermediate statistics such as the 138 shapes are computational comparisons, separate from the formal theorem claims.
* [readback.py](../paper/readback.py) compares the normalized text from both PDF readers, checks the metadata, signs and link targets, and checks the figure and five tables using integer arithmetic. For a separate typesetting check copy `paper/` to a fresh directory and run XeLaTeX, BibTeX and XeLaTeX twice on `paper`. The archived PDF was built with Tectonic 0.17.0, bundle v33, `SOURCE_DATE_EPOCH=1797811200` and UTC.

## Rebuild the Lean proofs

Start in this `formal/` directory in a fresh extraction with Git and the pinned Lean 4.36.0 toolchain. The [manifest](lake-manifest.json) fixes all nine upstream revisions. Only upstream builds may be cached. Allow for the Mathlib download and compilation of 184 local modules in sequence.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Sort \
  Mathlib.Algebra.GCDMonoid.Finset Mathlib.Data.Int.Basic
lake env python3 -u -B replay.py
```

Alternatively, give [replay.py](replay.py) the absolute `--lean` executable and `--packages` directory containing those nine Git checkouts with their built libraries. Use `--preflight` for dependency and inventory checks alone. Pass `--output` with a **new** directory to keep objects. The normal replay creates an empty temporary directory, resets the import path, compiles one module at a time with warnings as errors and checks that the compiled and source module lists agree.

The [shared audit](../../../tools/skills/project-lemma-publication/scripts/referee_replay.py) checks definitional equality against [the inventory](theorem-contracts.json) and [the statement sheet](../Statement.lean). It checks transitive axioms on every declaration in all local modules, as well as on the theorems and expected propositions. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [Changed propositions](changed-types.json) must each fail at their intended type comparison. [CheckInputs](CheckInputs.lean) and [CapControls](CapControls.lean) include ten rejected inputs such as a zero denominator, a lost contact, missing children, a repeated target and a wrong axis.

## Claim map

The IDs below match the inventory. Names in the right column belong to the `Seven` namespace unless indicated.

| Paper | IDs | Declarations |
| --- | --- | --- |
| Theorem 1, p. 1 | sharp-minimum, joint-minimum-profile, distinct-families, loss-exception | [minimum, inverse, separate_families, loss](Seven.lean) |
| Figure 1, Table 1 and reversal, pp. 1–2 | witness-examplep, witness-exampleq, witness-backwards | [exampleP, exampleQ, backwards](SevenExamples.lean) |
| Theorem 2, p. 2 | larger-gap, all-five-subsets, arbitrary-chain, orientation-control | [wider_end, pair_floor, two_sharp, opposite_end](Ends.lean) |
| Theorem 3, p. 2, first four input bounds | physical-erasures, critical-inputs, optimal-caps | [deletion, thresholds, table](Seven.lean) |
| Theorem 3, pp. 2 and 6–7 | exact-38, physical-average, sharp-every-cap | [exact38, average, allCaps](AllCaps.lean) |
| Endpoint counterexample and interval comparison, pp. 2–3 | endpoint-failure, same-diameter | [endpointFailure, sameDiameter](Comparisons.lean) |
| Equation (1), p. 3 | deletion-average, large-score | [SurviveSeven.total, SurviveSeven.high](SevenMass.lean) |
| Table 5, p. 7, in addition to exampleP | witness-example35, witness-example36 | [example35, example36](SevenExamples.lean) |
| Table 5, p. 7 | profile-37, profile-38, profile-39, profile-40, profile-42, profile-45, profile-47, profile-49 | [example37 through example49 at the indicated scores](AllCaps.lean) |

## Coverage inside Lean

### The minimum and loss of seven

[SevenBase](SevenBase.lean) defines a possible counterexample outside the copies of $P$. By (1) it suffices to take $s\le36$. Either $s\le33$ and the set is outside both families, or no erasure loses seven. [SevenParity](SevenParity.lean) divides out the common scale before splitting into parities. [SevenSingle](SevenSingle.lean) handles a singleton class with [the six-point theorem](Reflection019.lean) and checks the candidate sums of Table 3 even without the odd restriction. The six-point proof here adapts [019 v1](https://github.com/troytsv/project-lemma/tree/six-point-reflections-v1.0.0/problems/019-six-point-reflections/formal). In particular, [FiveChecked](FiveChecked.lean) splits the sorted triples of 45 rows across four modules to bound memory.

[SevenMarks](SevenMarks.lean) compares each extra representation to a chosen representative. There are $49-s$ such comparisons. In the $4+3$ case, even after marking three of them, more than nine remain for at most nine same-parity target pairs. In the $5+2$ case the same argument works through 33 with eleven pairs. The three initial contact forms are those of (3). At later steps, for each oriented source difference keep one source pair and mark the other comparisons that are formal identities. The checker verifies the limit on marks. Two unmarked comparisons on the same target pair force a new pair-sum equality or a new doubling equality. [SevenDemand](SevenDemand.lean) proves the resulting list of equations sufficient.

For a remaining $5+2$ case with no loss of seven, [SevenColumns](SevenColumns.lean) and [SevenMatching](SevenMatching.lean) force two common values in the minority columns. All five majority targets for either minority source must survive its erasure. One unresolved survival requirement supplies a new equation. [SevenPhysical](SevenPhysical.lean) joins the five initial forms to the integer set.

[SevenCert](SevenCert.lean) checks every required row. It either gives a collision of labels or a forbidden progression, or leads to a lower-dimensional list by a verified affine change of coordinates. [SevenSound](SevenSound.lean) proves that the checked transfers suffice. Distinguished labels retain their roles. The last lists have integer coordinates in rectangles of width $w$ and height $h$. A collision between two formal reflections gives a nonzero difference $(i,j)$ with $|i|\le3w, |j|\le3h$. The functional is proportional to $(j,-i)$, so testing primitive directions within these bounds, including the axes, suffices. [PlaneSound](PlaneSound.lean) proves coverage. [SevenBits](SevenBits.lean) and [SevenLeaf](SevenLeaf.lean) connect bit operations with the actual reflected sets. A nonnegative value $x$ occupies bit $6x$. Reduction modulo 63 counts the set bits exactly because $2^6\equiv1$ and there are at most 49 values.

### The exceptional upper bound at 38

[CapPhysical](CapPhysical.lean) starts with score 38 and all erasures at least 31. [CapColumns](CapColumns.lean) forces survivals directly. With one minority label $u$, each $2u-b$ for a different $b$ must survive. With two minority labels and one common value all five majority targets for each source must survive. [CapExtend](CapExtend.lean) handles an omitted label $x$ using $2u-x=2a-b$. If $a=x$, then $3x=2u+b$, so the other labels are multiplied by three. Otherwise $x=2u-2a+b$. With two common values at least one target in each pair must survive. These arguments replace the paper's graph enumeration.

For a $4+3$ split eleven comparisons allow one mark against nine target pairs. When two or three marks are needed, [CapMarks](CapMarks.lean) and [CapDemand](CapDemand.lean) add comparisons on three or four selected columns. If none holds, at least one or two same-parity pairs respectively are unavailable. This restores the strict inequality. [CapSound](CapSound.lean) checks the transfers. [CapProof](CapProof.lean) and [CapTrace](CapTrace.lean) finish by bounded directions or by projection perpendicular to every required row. [AllCaps](AllCaps.lean) combines this exclusion, the survival estimate and the examples with sharpness for every nonnegative input and output bound.

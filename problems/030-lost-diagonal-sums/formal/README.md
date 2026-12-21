# Proof and reproduction guide

Keep the complete source archive. The shared audit scripts sit under `tools/` next to `problems/`. The [paper](../paper/paper.pdf) and [worked example](../README.md) explain the result. The [29 statements](../Statement.lean) use the actual finite sets and expand the sums and images. [Reflection.lean](Reflection.lean) and [Diagonal.lean](Diagonal.lean) give the proof definitions.

For sums, the filter requires unequal entries **before** taking the image. The loss is a difference of cardinalities, so removing a representation while retaining its sum contributes zero. For reflections, use the entire Cartesian square. In an additive group the condition $x+z=y+y\Rightarrow x=y$ forces $z=y$ as well. The affine multiplier is nonzero in the field. In the ordered pair classification a single translation and multiplier act on both inputs.

## Short checks

In `problems/030-lost-diagonal-sums/` run the following with Python 3.10 or newer and assertions enabled. The first two checks use the standard library. The last uses pypdf 6.21.4 and pypdfium2 5.13.0.

```sh
python3 -B checks/physical.py
python3 -B checks/windows.py
python3 -B paper/readback.py
```

* [physical.py](../checks/physical.py) works directly with ordered input pairs. It covers every pair at primes through 7, including empty sets. At the primes 5 through 31 it checks every progression-free set containing 0 and 1. Any set of size at least two has such a copy. It checks the reverse construction, all 171 ordered equality examples at 19, the endpoint examples, a translation of only one input and the necessity of progression-freeness.
* [windows.py](../checks/windows.py) checks the local weights, the rigidity arithmetic, the 196 candidate triples of Table 2 and the ten rows of Table 3. It compares each list of coefficients to its Lean definition and detects a missing output and an unsafe replacement.
* [readback.py](../paper/readback.py) reads the shipped PDF twice, checks signs, metadata, links, Figure 1 and all four tables. It reconstructs the greedy choice of output forms independently. Text extraction flattens mathematical layout, including fractions and indices. Refer to the rendered formulas for their meaning. For a separate typesetting check, copy `paper/` to a new directory and run XeLaTeX, BibTeX and XeLaTeX twice on `paper`. The supplied PDF uses Tectonic 0.17.0, bundle v33, UTC and `SOURCE_DATE_EPOCH=1797811200`.

## Full Lean check

Start in this `formal/` directory in a fresh extraction. Use Git and the pinned Lean 4.36.0 toolchain. The [manifest](lake-manifest.json) pins nine upstream packages. Plan for the Mathlib cache and 35 local modules, compiled in dependency order.

```sh
lake exe cache get Mathlib.Algebra.Field.ZMod \
  Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Data.Finset.Prod \
  Mathlib.Data.ZMod.Basic Mathlib.GroupTheory.OrderOfElement Mathlib.Tactic.Abel \
  Mathlib.Tactic.IntervalCases Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum.Prime Mathlib.Tactic.Ring
lake env python3 -u -B replay.py
```

With prebuilt upstream libraries, pass [replay.py](replay.py) the absolute paths `--lean` and `--packages` for the compiler and the directory of pinned Git checkouts. The option `--preflight` stops after dependency and source checks. Use `--output` with a new directory to retain objects. The default uses a new temporary directory.

The driver verifies the compiler revision, all upstream revisions, the import list and reachability from the statement sheet. It resets the import path, uses one compiler at a time with warnings as errors and disables asynchronous elaboration. The Lean memory options are `-M6144` on Linux and `-M2850` elsewhere. The [shared audit](../../../tools/skills/project-lemma-publication/scripts/referee_replay.py) compares theorem types by definitional equality with the [inventory](theorem-contracts.json) and [statement sheet](../Statement.lean). It audits the transitive axioms of the expected statements, theorem declarations and every declaration in the local modules. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The driver also requires [all 29 altered propositions](changed-types.json) to fail at the intended comparisons.

## Claim map

The middle column uses the inventory IDs. The right column names declarations in `Reflection`.

| Paper | IDs | Declarations |
| --- | --- | --- |
| Theorems 1 and 2, pp. 1–2 | sharp-loss, sharp-reflections | [sharp_loss, sharp_reflections](Sharp.lean) |
| Equivalence, p. 2 | diagonal-centres, reverse-construction | [transfer](Sharp.lean), [realise](Loss.lean) |
| Quantitative bounds, pp. 1–2 and 5 | strict-loss, strict-prime | [pair_strict](Loss.lean), [strict_bounds](Sharp.lean) |
| Section 3 and Lemma 4, pp. 2–4 | moments, group-correlation, packing | [group_moments, group_bound, group_packing](Sharp.lean) |
| Small sets, pp. 5–7 | three, four, five | [three_cases](SmallLoss.lean), [four_classification, five_minimum](Sharp.lean) |
| Corollary 5 and Table 4, p. 7 | uniform, small-exceptions | [uniform, exception_iff](SmallLoss.lean) |
| Theorem 6, p. 8 | full-at-equality, endpoint, equal-boundary, extended-endpoint, linear-loss, larger-region | [no_missing, endpoint, equal, extended, linear, wide](Endpoint.lean) |
| Equality example and controls, pp. 1–3, 7–8 | extremal-set, extremal-pair, five-attained, progression-control, tiny-prime | [seed_facts](Loss.lean), [witness19, witness17, need_free, very_small](Examples.lean) |
| Endpoint examples, p. 8 | exact-endpoint, two-insufficient, exception-thirteen, five-insufficient | [witness11, witness7, witness13, witness5](Examples.lean) |

## How the finite checks cover all primes

[Arrows](Arrows.lean) and [Correlation](Correlation.lean) count differences in a group with injective doubling and tripling. [Packing](Packing.lean) and [Congruence](Congruence.lean) constrain multiplicities. [Expansion](Expansion.lean) combines the size bounds and [Strict](Strict.lean) rules out equality in the correlation estimate at a prime for sets of size at least four.

For the small sizes, [Sidon](Sidon.lean) treats the possibility that every nonzero difference has multiplicity one in the five-point equality test. [Forced](Forced.lean), [LineCases](LineCases.lean) and [Geometry](Geometry.lean) reduce the remaining cases to the forms on p. 6. Each input has the form $c+dt$. [Lines](Lines.lean) proves the general implication for any parameter at a prime at least 23. If two selected outputs agree, the relation $a+bt=0$ either fails outright or allows scaling the inputs by $b$. The resulting integers $bc-ad$ must still be distinct and progression-free. An interval of width 22 in their reflections then gives enough distinct residues.

[ShortWindows](ShortWindows.lean) and [SixWindows](SixWindows.lean) check these implications with exact coefficients. [SmallPrimes](SmallPrimes.lean) checks the smaller fields. [ExtremalShapes](ExtremalShapes.lean) and [Equality](Equality.lean) turn the survivors back into affine descriptions of the actual sets and ordered pairs. No Python table, numerical maximum in the literature comparison or previous Project Lemma theorem is an input axiom.

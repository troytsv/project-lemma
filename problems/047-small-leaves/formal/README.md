# Checking the packing theorems

The eleven proof modules use Lean 4.36.0 and its `Init` library. The verifier also uses Lean's kernel replay facilities. Use Python 3.11 or later. Keep the repository or the extracted proof archive intact, including the pinned referee scripts.

## Replay

From the repository root with Lean 4.36.0 on the path, run

```sh
python3 -I -B -X utf8 problems/047-small-leaves/formal/replay.py --sources
python3 -I -B -X utf8 problems/047-small-leaves/formal/replay.py --output /path/to/new-proof-directory
```

Choose a new directory outside the paper. For a specific binary add `--lean /path/to/lean`. Omitting `--output` uses temporary storage. The first command checks inputs only.

The full run checks the [source inventory](sources.json), [examples](../verification/README.md) and fresh builds. It replays dependencies from the declared roots, compares the [claims](../Statement.lean) with their compiled proof types and requires the designated changes to fail. A successful run writes `receipt.json`. The final status is

```text
PASS 047 | 11 modules | 23 contracts | 23 alterations | 9 direct rejections
```

## What the proof uses

A row is a list of distinct labels together with a natural weight. The order of labels within a row is irrelevant. A list of rows may repeat a row or assign it weight zero. The function `degree E I` sums the weights of every row containing all labels of $I$. In particular, `degree E []` is total weight. The type of labels needs decidable equality. A sparse list need not enumerate the whole ground set.

1. [SparsePositive](SparsePositive.lean) defines the divisibility tests, the link and the bound on a missing face. [OneColumn](OneColumn.lean) finds a block whose entire boundary has positive weight. [Subtract](Subtract.lean) subtracts one copy at a time and proves `Realizes`, including the number of blocks and the weight at **every** face.
2. [PackingDesign](PackingDesign.lean) subtracts a supplied prefix of old blocks and appends the new ones. For general capacities a block may repeat. For unit capacities, repeating it would cover one of its faces twice.
3. [FaceTable](FaceTable.lean), [Owners](Owners.lean) and [Spectrum](Spectrum.lean) pass from a supplied system to the shortfall bound. The predicate `Stuck` requires an uncovered face and, for every candidate block, a face already covered. The universal condition ranges over all distinct-label blocks, regardless of their order.
4. [PackingSharp](PackingSharp.lean) and [Extremes](Extremes.lean) prove sharpness. For the obstruction the equation between natural loads adds the central block back to the leave. Moving it to the other side gives the signed identity in the paper. For the packing result, the label type contains a distinct list of at least $t+2$ points. Its role is to produce a block absent from the system.
5. [PackingClient](PackingClient.lean) works on seven named points. [Paper047](Paper047.lean) exposes the contracts on small types for comparison. See the [statement map](../PUBLICATION.md) for the relation to the manuscript.

The [standalone sum](audit/ColumnSum.lean.in) and [endpoint checks](audit/EndsClient.lean.in) exercise the proof interface. The [deliberately wrong clients](audit/RejectPacking.lean.in) probe the domain and the inequalities. Rejection shows that the proof has the intended type. Physical counterexamples provide separate evidence against false generalizations.

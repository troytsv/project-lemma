# Checking the interval Chomp proof

Start with [the propositions](../Statement.lean). In `claim_all_offsets`, the hypothesis `4*c ≤ a+3` expresses the threshold without subtraction on natural numbers. The conclusion gives both winners by turn, an equivalence for **every** prospective opening, the offsets satisfying the eventual parity prediction and the loss just below the threshold for even offsets at least six. [ReadEvery.lean](ReadEvery.lean) proves it as `CheckEvery.raw`.

## From the game to the table

* [SpecSix.lean](SpecSix.lean) builds the semigroup by repeated addition. The empty sum is the poison. `JournalSix.Wins a c .B P` says that A can force a win when B must play on `P`.
* [Physical.lean](Physical.lean) keeps only the positive sums. Its `take` tests differences in the original semigroup. A smaller point survives automatically. Theorems `monoid`, `move`, `loses` and `equiv` connect the two descriptions, including the strategy trees and the winning openings.
* [AtlasFull.lean](AtlasFull.lean) completes the opening table. Its last case is the absence of a winning opening at `a = 29, c = 8`. The theorem `Interval.Atlas.sharp` treats the onset of the winner formula and the onset of the whole list separately. At `a = 4c − 4`, see [ReadSix.lean](ReadSix.lean) for six and [LastReefClose.lean](LastReefClose.lean) for larger even offsets.
* For even `c ≥ 10`, compare [ReadGrowing.lean](ReadGrowing.lean) at odd `a ≥ 3c + 1` with [ReadStrand.lean](ReadStrand.lean) at `a = 3c − 1`. The lists differ. [ReadEven.lean](ReadEven.lean) handles the even sizes in the main range for even `c ≥ 8`.
* [ReadBlind.lean](ReadBlind.lean) classifies responses depending only on the opponent's last move. [PosetReplies.lean](PosetReplies.lean) proves the general result on pairs and minimal layers, including intersections of remaining boards. Its two-round criterion assumes that play terminates. The final namespace supplies termination and the transfer to the interval game.
* [ReadCaps.lean](ReadCaps.lean) distinguishes a bound for finding one winning opening from a bound covering every winning opening. [ReadMenu.lean](ReadMenu.lean) asks for one list that works for all winning offsets up to a prescribed even limit.
* [ReadRayLengths.lean](ReadRayLengths.lean) concerns finite consecutive boards and cuts on the ray. Its lower size hypothesis applies to those boards. The full semigroup classification in `CheckEvery.raw` retains `4*c ≤ a+3`.

## Run the checks

Use the **complete source archive** with the top-level `tools` directory in place. The scripts require Python 3.11 or later with the standard `lzma` module. Install Lean 4.36.0 for the proof checks. From the extracted root, choose one command.

```sh
# Expand all sources and check the inventory and statement text. No Lean needed.
python3 -u -B problems/035-interval-chomp-openings/formal/replay.py --check --output inputs035

# Build and audit only the fixed-response part after validating all source inputs.
python3 -u -B problems/035-interval-chomp-openings/formal/replay.py --scope Fixed --jobs 3

# Build and audit the whole proof.
python3 -u -B problems/035-interval-chomp-openings/formal/replay.py --jobs 3 --output build035
```

From this directory the same commands begin with `python3 -u -B replay.py`. Use a fresh output directory outside `formal`, for example `--output ../build035`. Without `--output` the script uses a temporary directory. Use `--lean /path/to/lean` to choose the compiler. Every proof run starts with an empty object directory. The first command leaves the expanded sources under `inputs035/source/problems/035-interval-chomp-openings/formal`.

The complete build takes several hours. Allow space for about 0.82 GB of expanded sources and about 7.2 GB of compiled objects, plus logs, temporary files and the toolchain. The default is one compiler at a time. With `--jobs 3`, up to three light modules compile concurrently. A module runs alone if its source exceeds 1 MiB, its local imports exceed 512 MiB in total, or it belongs to the `CCoveStep` family or the [list of large reductions](proof_build.py). The audits also run one at a time. The compiler's memory setting does not bound total process memory.

| Scope | Compiled modules | Exact propositions | Alterations rejected |
| --- | ---: | ---: | ---: |
| `Fixed` | 21 | 21 | 31 |
| `All` (default) | 6,397 | 82 | 208 |

## What the replay checks

1. [sources.json](sources.json) gives byte counts, SHA-256 digests, imports and expected axiom reports. The 4,990 files of size 64 KiB or less are present here. That includes every theorem file in the index below. The 1,407 larger files are stored in 13 single-stream XZ bundles. Each expands to a concatenation in the recorded module order. [proof_inputs.py](proof_inputs.py) checks the stream, splits it at the recorded lengths, verifies each original byte sequence and reads it back. Preserve mixed line endings.
2. [proof_build.py](proof_build.py) compiles in import order with one Lean thread per compiler and warnings treated as errors. It checks all requested axiom reports and hashes the objects. Thirteen modules also print types with `#check`. The driver verifies these prefixes separately before reading the axiom reports. A regression test uses the two-line type at offset six and rejects an altered formula, an omitted type, an extra message and an unapproved axiom. Lean's distribution supplies the libraries. `CBulk` imports `Lean.Elab.Term` for literal elaboration. Five other files define tactic macros. The source checker lists these six files explicitly. No Mathlib installation is needed.
3. [proof_audit.py](proof_audit.py) loads all roots together to inspect the declarations, including repeated theorem names. It separates the two large dependency traversals to limit peak memory. The shared referee checks the transitive axioms of every local declaration, including helpers outside the main proof paths. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The per-module counts must agree with the import audit.
4. [theorem-contracts.json](theorem-contracts.json) supplies the exact expected theorem types. The script checks the rendered propositions and their links to the proofs. It also tests the six original entry statements separately. [ReplyTests.lean.in](audit/ReplyTests.lean.in) includes an empty board, a valid pair, a three-cycle that fails at the second round and a limit of successive layer removals.
5. [alterations.json](alterations.json) changes each expected type once. A second change to the odd size bound admits the previous odd size. The [entry tests](audit/entry-controls.json) add 125 targeted changes. Each must fail at its assigned type comparison, with the expected name and diagnostic. These tests detect changes in the specified propositions. Some changes preserve mathematical truth, such as shifting a bound across a size excluded by parity.

With a retained build, `objects.json` lists the compiled hashes. Under `audit/`, see `referee.log` for individual module and statement results, `dependencies/counts.json` for the cross-check and `negative.json` for named rejection locations. Run `python3 -B audit/test_inputs.py` from this directory for small tests of the archive and diagnostic checks.

## Hosted verification

The commands above build the proof in a single workspace. The [GitHub workflow](../../../.github/workflows/interval-chomp-openings.yml) divides the same fresh build among three runners to keep each job within its time limit. Every runner checks the same source ZIP against the same commit. [The partition](ci_groups.py) follows imports to their ultimate local dependencies.

| Job | Modules compiled | Ultimate dependencies |
| --- | ---: | --- |
| Tables | 1,070 | Only `CBulk`, `CTable` or both |
| Six | 2,009 | Only `SpecSix` |
| Join | 3,318 | All remaining combinations, including modules based on `FiniteRule` |

The first two jobs can run independently. Each records the source and object hashes, the hashes of direct imports, the compiler, the revision and the workflow run. The last job checks both manifests against digests received from those jobs. It checks all 3,079 objects, including fifteen that the remaining compilation does not import. The size test for a heavy module counts the entire import closure across all three jobs. Each runner uses at most two light compilers. The final runner performs the full audits over the combined set of 6,397 modules.

The [first targets](ci_groups.py) put large reductions near the start of each job. The tables job starts with 49 modules, including the largest source, `CCoveData`, and four of the longest reductions using it. It also checks the wide tables `WCapeT142` and `WCrestT66`. The six job runs the fixed-response checks in a separate temporary directory. Its main build starts with 136 modules, including `TinyNineV0607Data` and the multiline type in `TinySixShortOddRule`. The join starts with 104 new modules, including `ReadSix` with 1,049 direct and indirect imports and three modules using objects from both jobs. These early compilations count toward the full build. The separate fixed-response check supplies no objects or receipt to it.

On Linux, the driver sets `MALLOC_ARENA_MAX=1` for compiler processes. This limits glibc to one allocation arena during large kernel reductions. The build requests a Lean memory limit of 6 GiB for a light compilation and 12 GiB for a heavy one. If a light process reports the kernel memory limit and leaves no object, the driver saves its log, waits for the other processes and retries that source once in a fresh process running alone. Pending modules with the same nonempty set of direct imports then run alone too. The source hash, exit code, reports and object checks still apply. No dependent module can start until the compilation passes. An unfinished object or a failed second attempt stops the build.

[Handoff tests](../verification/ci_controls.py) exercise missing objects, changed imports and mismatched runs on small test data. The temporary object files used by the workflow expire. Readers can reproduce the full check from the source ZIP alone.

## Index of exact propositions

Each identifier links to its proposition in [Statement.lean](../Statement.lean). The last column links to the file declaring its proof. The indices follow the order in the statement file.

| Identifier | Lean theorem | Source |
| --- | --- | --- |
| [positive-board](../Statement.lean#L24) | `Physical.equiv` | [Physical.lean](Physical.lean) |
| [all-offsets](../Statement.lean#L34) | `CheckEvery.raw` | [ReadEvery.lean](ReadEvery.lean) |
| [sharp-thresholds](../Statement.lean#L60) | `Interval.Atlas.sharp` | [AtlasFull.lean](AtlasFull.lean) |
| [large-offset-winners](../Statement.lean#L74) | `CheckLarge.winner` | [ReadLarge.lean](ReadLarge.lean) |
| [offset-six](../Statement.lean#L80) | `CheckSix.raw` | [ReadSix.lean](ReadSix.lean) |
| [even-multiplicity](../Statement.lean#L90) | `CheckEven.raw` | [ReadEven.lean](ReadEven.lean) |
| [odd-multiplicity](../Statement.lean#L98) | `CheckGrowing.raw` | [ReadGrowing.lean](ReadGrowing.lean) |
| [preceding-odd-multiplicity](../Statement.lean#L106) | `CheckStrand.raw` | [ReadStrand.lean](ReadStrand.lean) |
| [search-bounds](../Statement.lean#L114) | `CheckCaps.raw` | [ReadCaps.lean](ReadCaps.lean) |
| [sum-model](../Statement.lean#L130) | `Physical.monoid` | [Physical.lean](Physical.lean) |
| [interval-elements](../Statement.lean#L136) | `Interval.member` | [Rule.lean](Rule.lean) |
| [conjecture](../Statement.lean#L141) | `Interval.Atlas.resolution` | [AtlasFull.lean](AtlasFull.lean) |
| [six-opening](../Statement.lean#L146) | `CheckSix.exactStart` | [ReadSix.lean](ReadSix.lean) |
| [odd-offsets](../Statement.lean#L151) | `CheckOddOffsets.raw` | [ReadOddOffsets.lean](ReadOddOffsets.lean) |
| [common-list](../Statement.lean#L161) | `CheckMenu.raw` | [ReadMenu.lean](ReadMenu.lean) |
| [common-list-example](../Statement.lean#L169) | `CheckMenu.four` | [ReadMenu.lean](ReadMenu.lean) |
| [common-list-minima](../Statement.lean#L174) | `CheckMenu.examples` | [ReadMenu.lean](ReadMenu.lean) |
| [fixed-opening](../Statement.lean#L183) | `CheckBlind.raw` | [ReadBlind.lean](ReadBlind.lean) |
| [fixed-initial](../Statement.lean#L191) | `CheckBlind.second` | [ReadBlind.lean](ReadBlind.lean) |
| [fixed-ray](../Statement.lean#L196) | `CheckBlind.ray` | [ReadBlind.lean](ReadBlind.lean) |
| [fixed-strategy](../Statement.lean#L201) | `CheckBlind.plays` | [ReadBlind.lean](ReadBlind.lean) |
| [fixed-cut](../Statement.lean#L206) | `CheckBlind.bridge` | [ReadBlind.lean](ReadBlind.lean) |
| [fixed-inverse](../Statement.lean#L211) | `CheckBlind.involution` | [ReadBlind.lean](ReadBlind.lean) |
| [fixed-pairing](../Statement.lean#L216) | `Fixed.React.fixed` | [Blind.lean](Blind.lean) |
| [fixed-minimal](../Statement.lean#L221) | `Fixed.Fixed.bottom` | [Fixed.lean](Fixed.lean) |
| [fixed-deletion](../Statement.lean#L226) | `Fixed.Fixed.minus` | [Fixed.lean](Fixed.lean) |
| [order-pairs](../Statement.lean#L232) | `PosetReplies.fixed_pairs` | [PosetReplies.lean](PosetReplies.lean) |
| [order-layers](../Statement.lean#L241) | `PosetReplies.minimal_layers` | [PosetReplies.lean](PosetReplies.lean) |
| [order-two-rounds](../Statement.lean#L251) | `PosetReplies.two_rounds` | [PosetReplies.lean](PosetReplies.lean) |
| [response-tree](../Statement.lean#L260) | `IntervalReplies.strategy` | [PosetReplies.lean](PosetReplies.lean) |
| [response-termination](../Statement.lean#L265) | `IntervalReplies.terminates` | [PosetReplies.lean](PosetReplies.lean) |
| [response-rounds](../Statement.lean#L269) | `IntervalReplies.two_moves` | [PosetReplies.lean](PosetReplies.lean) |
| [response-layers](../Statement.lean#L277) | `IntervalReplies.pairs` | [PosetReplies.lean](PosetReplies.lean) |
| [reduced-openings](../Statement.lean#L285) | `Interval.physicalOpen` | [Play.lean](Play.lean) |
| [positive-loss](../Statement.lean#L290) | `CheckTail.transfer` | [ReadTail.lean](ReadTail.lean) |
| [exit-recurrence](../Statement.lean#L295) | `Interval.recursion` | [Play.lean](Play.lean) |
| [finite-projection](../Statement.lean#L300) | `Interval.Gate.equiv` | [Projection.lean](Projection.lean) |
| [opening-projection](../Statement.lean#L306) | `Interval.Gate.moves` | [Projection.lean](Projection.lean) |
| [strip-removal](../Statement.lean#L313) | `Interval.Local.gate` | [Freeze.lean](Freeze.lean) |
| [strip-openings](../Statement.lean#L319) | `Interval.Local.openings` | [Freeze.lean](Freeze.lean) |
| [double-cut](../Statement.lean#L326) | `Interval.doubleSilence` | [Silence.lean](Silence.lean) |
| [odd-stages](../Statement.lean#L332) | `CheckGrowing.stages` | [ReadGrowing.lean](ReadGrowing.lean) |
| [odd-translation](../Statement.lean#L336) | `Rim.transfer` | [Transport.lean](Transport.lean) |
| [special-pair](../Statement.lean#L342) | `Rim.Path.special` | [LayoutExit.lean](LayoutExit.lean) |
| [boundary-pair](../Statement.lean#L347) | `Rim.Path.anchor` | [LayoutExit.lean](LayoutExit.lean) |
| [odd-exclusions](../Statement.lean#L353) | `EdgePass.proved` | [EdgePass.lean](EdgePass.lean) |
| [even-tests](../Statement.lean#L357) | `CheckEven.tests` | [ReadEven.lean](ReadEven.lean) |
| [even-openings](../Statement.lean#L361) | `CheckEven.exactTwo` | [ReadEven.lean](ReadEven.lean) |
| [odd-length](../Statement.lean#L366) | `CheckGrowing.enumerate` | [ReadGrowing.lean](ReadGrowing.lean) |
| [preceding-length](../Statement.lean#L372) | `CheckStrand.enumerate` | [ReadStrand.lean](ReadStrand.lean) |
| [preceding-endpoints](../Statement.lean#L378) | `CheckStrand.endpoints` | [ReadStrand.lean](ReadStrand.lean) |
| [finite-certificate](../Statement.lean#L384) | `CheckGame.correct` | [FiniteRule.lean](FiniteRule.lean) |
| [interval-lengths](../Statement.lean#L391) | `CheckRayLengths.raw` | [ReadRayLengths.lean](ReadRayLengths.lean) |
| [positive-move](../Statement.lean#L413) | `Physical.move` | [Physical.lean](Physical.lean) |
| [positive-loss-tree](../Statement.lean#L419) | `Physical.loses` | [Physical.lean](Physical.lean) |
| [poisoned-classification](../Statement.lean#L424) | `Interval.Atlas.complete` | [AtlasFull.lean](AtlasFull.lean) |
| [attained-bounds](../Statement.lean#L429) | `Interval.Atlas.extremal` | [AtlasBounds.lean](AtlasBounds.lean) |
| [first-offsets](../Statement.lean#L438) | `Interval.tiny123` | [Tiny123.lean](Tiny123.lean) |
| [maximum](../Statement.lean#L443) | `Interval.Tiny.noTop` | [Tiny123Small.lean](Tiny123Small.lean) |
| [two-no-opening](../Statement.lean#L448) | `Interval.Tiny.two` | [Tiny123Small.lean](Tiny123Small.lean) |
| [three-no-opening](../Statement.lean#L452) | `Interval.Tiny.three` | [Tiny123Three.lean](Tiny123Three.lean) |
| [four-odd-cut](../Statement.lean#L456) | `Interval.Rotor.FourOdd.lower` | [RotorFour.lean](RotorFour.lean) |
| [four-even-cut](../Statement.lean#L461) | `Interval.Rotor.FourEven.lower` | [RotorFour.lean](RotorFour.lean) |
| [five-cuts](../Statement.lean#L466) | `Interval.fiveCuts` | [TinyFive.lean](TinyFive.lean) |
| [seven-cut](../Statement.lean#L472) | `Interval.sevenCut` | [TinyFiveSeven.lean](TinyFiveSeven.lean) |
| [nine-cut](../Statement.lean#L477) | `Interval.nineCut` | [TinyNine.lean](TinyNine.lean) |
| [larger-odd-cut](../Statement.lean#L482) | `CheckCoast.shield` | [ReadCoast.lean](ReadCoast.lean) |
| [eight-cut](../Statement.lean#L487) | `Interval.Eight.silence` | [TinyEight.lean](TinyEight.lean) |
| [eight-at-twenty-nine](../Statement.lean#L492) | `Eight29.cut639` | [Eight29Done.lean](Eight29Done.lean) |
| [six-boundary-cut](../Statement.lean#L496) | `Twenty.silent` | [Twenty.lean](Twenty.lean) |
| [larger-even-boundary-cut](../Statement.lean#L500) | `EvenG.LastFront.Reef.cutAt` | [LastReefClose.lean](LastReefClose.lean) |
| [larger-even-boundary-loss](../Statement.lean#L505) | `EvenG.LastFront.Reef.loses` | [LastReefClose.lean](LastReefClose.lean) |
| [ray-translation](../Statement.lean#L510) | `Blocks.advance` | [QuietLengths.lean](QuietLengths.lean) |
| [odd-ray-cut](../Statement.lean#L515) | `Layers.consecutive` | [FloorBound.lean](FloorBound.lean) |
| [even-ray-cut](../Statement.lean#L520) | `Layers.Ray.evenTail` | [EvenRayClose.lean](EvenRayClose.lean) |
| [ray-neighbours](../Statement.lean#L525) | `Fixed.paired` | [FixedReturn.lean](FixedReturn.lean) |
| [column-base](../Statement.lean#L530) | `Interval.Rotor.square` | [RotorBoardColumn.lean](RotorBoardColumn.lean) |
| [column-cut](../Statement.lean#L535) | `Interval.Rotor.removal` | [RotorBoardOrder.lean](RotorBoardOrder.lean) |
| [column-range](../Statement.lean#L542) | `Interval.Rotor.cap_le` | [RotorBoardOrder.lean](RotorBoardOrder.lean) |
| [column-update](../Statement.lean#L546) | `Interval.Rotor.Represents.play` | [RotorBoardPlay.lean](RotorBoardPlay.lean) |
| [column-minimum](../Statement.lean#L553) | `Interval.Rotor.Good.play` | [RotorBoardPlay.lean](RotorBoardPlay.lean) |
| [word-rule](../Statement.lean#L560) | `Interval.Rotor.loss_iff` | [RotorBoardPlay.lean](RotorBoardPlay.lean) |

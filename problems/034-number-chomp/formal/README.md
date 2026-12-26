# Checking the reduction

Start with [the exact propositions](../Statement.lean). The first one, `claim_explicit_reduction`, combines the charged program and the two winner equivalences for its output. [Reduction.lean](Reduction.lean) proves it as `Chomp.Loom.Cost.encoded_reduction`. An input supplies a vertex count and an explicit list of in-range pairs of unequal vertices. No auxiliary labelling or winning move is supplied.

## Run the proof checks

Extract the complete source archive. Keep its `tools` directory in place. From the directory containing this file, use Python 3.11 or later and Lean 4.36.0.

```sh
python3 -u -B replay.py
```

The script runs one Lean process at a time. Use `--lean /path/to/lean` to select an executable. Use `--output /path/to/new-directory` to keep the sources, objects and logs in a new directory. The default uses a temporary directory. The command `python3 -B replay.py --check` checks the inventory and generated statement text only.

The replay needs the Lean distribution and the Python standard library. The mathematical modules import only other modules here and Lean's `Init`. The audit code uses the Lean distribution's inspection and kernel replay APIs. There is no search for graph instances and no expansion of a full gap table during the proof.

## Reading the proof

Names in the table omit the prefix `Chomp.`. The [module inventory](sources.json) gives the direct imports and SHA-256 of every source. The [contract inventory](theorem-contracts.json) pairs the independently stated types with their theorem names.

| Part of the argument | Starting points in the sources | What to check |
| --- | --- | --- |
| Input and game rules | [CostCore](CostCore.lean), [Reduction](Reduction.lean), [ClosedOut](ClosedOut.lean), [Actual](Actual.lean), [MatchLiteral](MatchLiteral.lean) | `Loom.Cost.edge_list` admits an edge in either orientation. `Match.sourceMove` removes the closed neighbourhood. `Match.targetMove` tests a positive move against every earlier choice using the original semigroup. |
| Passage to a finite board | [Multiples](Multiples.lean), [Conjugate](Conjugate.lean), [Footprint](Footprint.lean), [Actual](Actual.lean) | After a legal opening $x$ there are $x-1$ safe points. If every integer above $F$ belongs to the semigroup, `Actual.horizon` suffices at every depth at least $x+F+1$. In the paper, the letter $N$ counts label indices. In the defensive lemmas below, $N$ denotes a board cutoff instead. There is no cutoff on the opening. |
| Encoding the graph by parity | [ClosedOut](ClosedOut.lean), [MatchInput](MatchInput.lean), [YarnGrid](YarnGrid.lean) | `Chain.Arena.convert` preserves the graph outcome in the coin game. The forced switch reverses whose turn it is, as reflected in `Match.kayles`. The diagonal includes the switch. |
| Two-level positions | [Crown](Crown.lean), [CardRepair](CardRepair.lean), [CardWall](CardWall.lean), [GardenDamage](GardenDamage.lean), [GardenCentral](GardenCentral.lean) | `Spikes.one_layer` treats a common row. The two finite incidence tests support the replies in `Garden.Stand.step` and `.roof`. The one-even-group condition is in `Garden.partly`. |
| Initial remainder and isolated moves | [GardenLaw](GardenLaw.lean), [GardenGate](GardenGate.lean), [PanelSpare](PanelSpare.lean) | `Garden.Deck.start` transfers the parity game. `Garden.Deck.one` requires membership in the specified group. `Garden.Deck.bits` gives a losing position or an isolated move to one. `Fence.swap` allows substitution of another isolate. |
| From incidences to integer sums | [LoomMap](LoomMap.lean), [Tine](Tine.lean), [Heddle](Heddle.lean), [WarpResult](WarpResult.lean) | `Loom.Tine.missing` identifies the omitted summand and `.layout` checks the actual sets. `Loom.Script.across` combines the geometric and strategic hypotheses. |
| All competing openings | [PanelJoint](PanelJoint.lean), [PanelNet](PanelNet.lean), [PanelMain](PanelMain.lean), [TailFight](TailFight.lean) | `Fence.Net.no_save` treats a second deletion. `Fence.Net.short` supplies replies below the cutoff. `Fence.no_start` uses the paired tail for larger attacks. Only under the exposed-board and strategy hypotheses does `Fence.Net.complete` reduce the question to $m$. |
| Composite replies and opposite parities | [SealJoin](SealJoin.lean), [WeftRobust](WeftRobust.lean), [WarpSeries](WarpSeries.lean) | `Screen.Guards.finish` gives the omission property. `Repeat.robust` turns a choice of width into enough surviving pairs of opposite parity. |
| Decoding and bounds | [WarpResult](WarpResult.lean), [WarpSize](WarpSize.lean), [WarpTable](WarpTable.lean), [NumberChomp](NumberChomp.lean) | `Loom.gap_reduction` covers every even $m\ge80J$. The last bit is a gap and every later integer is present. `Loom.number_chomp` takes $m=80J$. `Loom.table_winner` unfolds the winning condition, and `Loom.exactShape` gives the atom and pseudo-Frobenius counts. |
| Time bound | [CostCore](CostCore.lean), [CostBasic](CostBasic.lean), [CostGrid](CostGrid.lean), [CostNames](CostNames.lean), [CostBits](CostBits.lean), [CostTrace](CostTrace.lean) | `Loom.Cost.polynomial_time` charges the entire canonical word as a function of vertices plus edge entries. `table_time` also charges the magnitude of a supplied shift. `repricing` allows any fixed polynomial charge per call as a function of its local volume. |
| Examples | [SevenBits](SevenBits.lean), [Reduction](Reduction.lean), [independent checks](../verification/README.md) | `Seven.example_word` separates openings 4 and 5. `Loom.Cost.two_graphs` proves no opening wins for the empty graph's image and $m$ wins for the one-vertex graph's image. |

In the size formulas, `Loom.height`, `amount`, `fuel` and `unitSize` give the paper's $k,t,N,J$. `Yarn.width k` adds one empty slot exactly when $(k+1)^2$ is even. This adds $k\bmod 2$. The upper bound replaces the slot count by $(k+2)^2$. The power 52 applied to a quadratic gives degree 104.

## What the audits establish

1. [The driver](replay.py) verifies the pins and import closure, then compiles all 179 sources into a fresh directory. It sets `LEAN_PATH` to that directory. Compilation warnings are errors.
2. [The kernel check](audit/Kernel.lean.in) follows dependencies through types, proof terms and inductive declarations from the 60 named theorems. It starts with an environment containing `Init`, replays the reached declarations and compares the resulting types and proof terms of the roots. Every listed module must contribute. The per-module counts go to `kernel.log`.
3. The shared referee tools compare the expected propositions with the actual kernel theorem types by definitional equality. They also check [Statement.lean](../Statement.lean) and audit the transitive axioms of **every** declaration in all 179 modules. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See `referee.log`.
4. The driver replaces each proposition by its [altered version](alterations.json). Every comparison must fail at the specified theorem with the expected error. Syntax errors, timeouts and unrelated failures invalidate the check. See `alterations.log`.

Lean proves the winning and losing assertions used in the reduction. The paper also gives arguments using numerical game values. The interpretation of the charged program by an ordinary machine, indexing of explicit graphs and Schaefer's hardness theorem supply the conventional complexity inference. This result gives no space upper bound for arbitrary gap tables.

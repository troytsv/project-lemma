# Verify all 22 games

The source archive includes Lean 4.36.0's toolchain pin, the exact Lake dependency manifest, the verifier, and the 22 compressed game inputs. The release uses the existing Project Lemma exact theorem gate in `tools/skills/project-lemma-publication/scripts/formal_gate.py`, included at the archive root.

From `problems/005-interval-semigroup-chomp/formal`, obtain the pinned Mathlib objects and run the replay with an empty problem build.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.Finset.Basic Mathlib.Data.Finset.Card
lake env python3 -B replay.py
```

The replay checks both hashes from the manifest for each input, generates its certificate modules into a fresh temporary directory, and kernel-checks every module. Run a smaller selection by appending `--games 7,3 8,4`. The [exact inventory](theorem-contracts.json) has one game specification and one physical claim per case. The audit requires the exact propositions and permits only propositional extensionality, classical choice, and quotient soundness. The two deliberately altered claims must be rejected for the first-player opening at `(7,3)` and the second-player claim at `(14,8)`. A complete replay ends with counts of 22 games, 44 contracts, and two rejections.

From the numbered problem directory, `python3 -B check_profiles.py` runs the independent minimax checker. It starts with the same original state data and verifies the state lists, recurrence, first openings, and the second-player windows independently of the Lean verifier. Its [recorded replay](../data/independent-replay.json) also identifies the two rejected data perturbations. Use an optional `--receipt` path to record a fresh replay without editing the supplied receipt.

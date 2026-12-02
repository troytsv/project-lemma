# Formal verification

Lean 4.36.0 and the upstream Git revisions pinned in [lake-manifest.json](lake-manifest.json) reproduce the proof. From this folder run:

```sh
lake exe cache get $(python3 -B replay.py --upstream-imports)
lake env python3 -B replay.py
```

The replay builds the proof modules from their sources into an empty temporary directory, with warnings treated as errors. It matches the physical theorems against independently stated [exact contracts](theorem-contracts.json), checks the transitive axioms of both sides, and checks that [altered statements](negative-controls.json) are rejected. Its only allowed axioms are `Classical.choice`, `propext`, and `Quot.sound`. Computational proof steps reduce in the Lean kernel.

From the problem directory run both independent incidence checks:

```sh
python3 -B checks/verify.py
python3 -B checks/affine.py
```

The first regenerates the block orbits and checks the 560 actual triples, the 10,153 distinct orbit pairs, parity certificates, and relabellings. The second uses the published starter blocks and the five pairs in the paper to reconstruct the smaller parity certificate and independently produce the twelve isomorphic host designs.

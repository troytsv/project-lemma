# Formal verification

Use the pinned Lean 4.36.0 toolchain and the dependency revisions in
`problems/001-mills-number-14/formal/lake-manifest.json`. The Linux archive
hash and dependency revision check are recorded in
[the verification workflow](../../../.github/workflows/sparse-critical-sumsets.yml).
The SHA-256 of the manifest with LF line endings is
`aea88bdb8fa5e97cd80b9daba227d26b64f920e06d2ce2a7dceba16c7d0e0f8c`.

From the pinned Lake directory, populate the Mathlib cache and run the formal gate.

```sh
lake exe cache get \
  Mathlib.Tactic Mathlib.Data.Fintype.Pigeonhole Mathlib.Data.Finset.NAry \
  Mathlib.Data.Finset.Max Mathlib.Data.ZMod.Basic Mathlib.Data.Finset.Prod \
  Mathlib.Algebra.Field.ZMod Mathlib.Data.Nat.Factorial.Basic \
  Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite \
  Mathlib.Combinatorics.SimpleGraph.Triangle.Removal \
  Mathlib.Combinatorics.Additive.PluenneckeRuzsa
lake env python3 -B ../../004-sparse-critical-sumsets/formal/replay.py
```

The replay builds every local module into an empty temporary directory
with warnings treated as errors. The optional `--overlay` flag can point
to a directory containing additional Mathlib objects already compiled from
the same dependency pin. GitHub Actions uses the pinned Lake cache.
The gate in `tools/skills/project-lemma-publication/scripts/formal_gate.py`
compares each theorem against the proposition in
[`theorem-contracts.json`](theorem-contracts.json) inside Lean and audits
the transitive axioms on both sides. The allowlist is `propext`,
`Classical.choice` and `Quot.sound`.

## Proof dependencies

| Claim | Checked modules |
| --- | --- |
| Integer (3\ell) reflection growth | `Basics`, `IntegerExpansion`, `Problem004` |
| Prime-field growth and endpoint under (p>6^{\ell-1}) | `Rectify` transfers the integer result by a six-box lift. `Critical` supplies the endpoint defect reduction used in `Problem004`. |
| One cutoff for all cardinalities (\ell\ge5) | `TriangleLabels` constructs the tripartite graph. `RemovalEstimate` invokes the pinned triangle removal theorem. `UniformCutoff` uses the Ruzsa triangle inequality and composes with the original prime-field result and defect reduction. |
| Transfer through an order-three integer Freiman model and failure of order-two collision preservation | `FreimanTransfer` invokes the original integer growth and defect results and checks a five-point order-two witness. |
| Five-point growth, its three small-prime equality examples, and the endpoint at every prime | `FiveBridge` reduces large primes to two affine templates. `FiveLinearCertificate` proves the certificate checker's soundness. `FiveTemplateCore` verifies that its rows encode distinctness, progression-freeness and actual reflections. `FiveReflectionData` supplies the two generated certificates, which `FiveReflectionChecked` checks with kernel `decide`. `FiveSmall` handles primes below 29 with affine-normalized finite enumeration and checks the witnesses. `FiveReflectionTheorem` assembles both prime ranges and applies the defect reduction. |

At a certificate fork, if fewer than twelve reflection values exist,
two of the twelve selected expressions must coincide. The checker covers
all 66 unordered pairs. At a leaf, an integer combination of the
accumulated collision rows must equal a multiple of a verified nonzero
row, with the multiplier coprime to every prime at least 29.
The two trees have 454 forks and 29,512 leaves in total, with depth at
most five. Lean replays integer combinations and row provenance in the
kernel. Its soundness proof covers every prime at least 29.

## Independent checks

From `problems/004-sparse-critical-sumsets`, run

```sh
python3 -B check_examples.py
python3 -B check_five_points.py
python3 -B check_five_certificate.py formal/FiveReflectionData.lean
```

The first script checks 3,824 integer examples and 24 explicit lifts.
The second compares two enumeration methods through prime 79.
The third checks every certificate branch and row independently in Python.
The generator is `make_five_certificate.py`. Pass the path of a fresh
output file and compare it byte for byte to `formal/FiveReflectionData.lean`.
The generated LF file has SHA-256
`27af6f1a4afad4ba185a7b38cfd7d861892a2cf13088b249a01889d1926bc468`.

## Local replay receipt

The flat checkout replay with the pinned Windows Lean 4.36.0 binary and
the pinned Mathlib overlay passed all 17 local modules and all 15 exact
contracts in 259.01 seconds elapsed. Lean's commit was
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The certificate data compiled
in 57.22 seconds, the large-prime kernel check took 26.62 seconds, the
small-prime module took 57.31 seconds, and the exact contract and axiom
audit took 8.42 seconds. The independent Python checks and byte-for-byte
certificate regeneration also passed.

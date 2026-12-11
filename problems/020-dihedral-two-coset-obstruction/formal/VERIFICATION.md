# Replaying the two-coset and one-overlap results

Run these commands from the Problem 020 directory in the repository or extracted source archive. The archive includes the referee and publication helpers at the relative paths used by the replay.

## Polygon witnesses and quotient profiles

```sh
python3 -B checks/check_witnesses.py
python3 -B checks/check_profiles.py
python3 -B checks/check_one_overlap.py
cc -std=c11 -O3 -Wall -Wextra -Werror checks/direct31.c -o /tmp/lemma020-direct31
/tmp/lemma020-direct31
```

The polygon check composes explicit vertex permutations. It checks both possible orientations of the order-50 basis, the published order-98 control, and single-element deletions of each witness. The quotient-profile check tests the numerical profile independently of the Lean proof.

For the one-overlap result, the Python program checks both orientations of an order-18 physical basis. It enumerates the centered profiles at primes 3, 7 and 13. The C program enumerates all 37,442,160 labeled profiles at 31 and computes the candidate partner in the symmetric group algebra over the field of 31 elements. Of those profiles, 1,305 satisfy the mixed equation, 1,050 also meet the ordered rotation count, and zero meet the unordered-pair bound. The program checks each count, including the sum of the orbit sizes.

## Lean kernel and theorem contracts

Use Lean 4.36.0 and its matching Lake executable.

```sh
cd formal
python3 -B replay.py --sources-only
lake exe cache get $(python3 -B replay.py --cache-modules)
python3 -B replay.py
```

Supply `--packages /path/to/.lake/packages` to use existing checkouts and compiled dependencies, and `--lean /path/to/lean` to select the executable. The replay checks the nine package revisions and the two upstream source hashes. It rebuilds all 97 proof and specification modules into a fresh directory. Each module uses a separate Lean process with one worker and strict warnings.

| Claim | Theorem | Specification |
| --- | --- | --- |
| Physical two-coset exclusion | `Two020.no_two_cosets` | `Spec020.exclusion` |
| Sharp example at five | `Two020.exists_two_coset_basis_five` | `Spec020.five` |
| Either orientation of 5 and 10 at seven is impossible | `excludes_5_10_at_seven` | `SpecOneOverlap020.seven` |
| Either orientation of 10 and 17 at thirteen is impossible | `excludes_10_17_at_thirteen` | `SpecOneOverlap020.thirteen` |
| Either orientation of 26 and 37 at thirty-one is impossible | `excludes_26_37_at_thirty_one` | `SpecOneOverlap020.thirtyOne` |
| A size-seven basis exists in both orientations at three | `exists_sharp_one_surplus_at_three` | `SpecOneOverlap020.three` |
| Excluding all normalized branches rules out the physical split | `excludes_sharp_split_of_checked_branches` | `SpecOneOverlap020.branchBridge` |

The last five theorems are in the `OneOverlap020.PhysicalSpecification` namespace. The independent definitions use exponents of the actual rotations and reflections and the quotient operation in the dihedral group. The universal theorem has an explicit finite-rejection hypothesis. The three concrete exclusions discharge it or the equivalent full-domain condition.

In the manuscript, Theorems 1 and 2 are the original two-coset statements. Theorem 3 comprises the three finite exclusions, and Theorem 4 is the positive example at three. Section 6 derives the quotient constraints used by the general bridge. The correspondence from physical quotients to independent exponents, split classification and symmetric representatives is in [PhysicalSpecification020.lean](PhysicalSpecification020.lean). The cyclic profile inequalities enter the physical proof in [PhysicalProfiles.lean](PhysicalProfiles.lean). The normalization of the smaller profile is in [OneOverlapProfileNormalize020.lean](OneOverlapProfileNormalize020.lean), and the inverse and parity tests are linked to the finite domain in [CertifiedPhysical.lean](CertifiedPhysical.lean) and [PhysicalBranch020.lean](PhysicalBranch020.lean).

The publication gate requires each theorem to have the exact type of its specification. The referee then audits every local kernel declaration and the seven propositions in [Statement.lean](../Statement.lean). Both gates allow only `propext`, `Classical.choice` and `Quot.sound`. The hosted workflow builds the source ZIP from its checkout commit, verifies its contents against Git, unpacks it and performs the clean Lean build there. Its `referee-audit` artifact binds the source ZIP digest, modules, statement and contracts to that commit.

## Linux replay measurements

The standard Linux workflow checks available system and container memory before selecting a Lean allocation limit. It requests that core dumps be disabled and records each certificate block's CPU time and peak resident memory. Part08 has 28 candidates satisfying the full partner-symmetry test, the largest such count in any block. Part25 performs 69,235 trial-divisor tests, the largest count among the 64 blocks. These modules run first. Each block contains between 57,873 and 57,877 words. The forecast uses the slowest observed pilot time per word or the running average, whichever is larger, adds three percent to the estimate for the remaining words, and reserves time for the final audits. If the projection exceeds this run's 85 CPU minutes, or a process comes within 1 GiB of the selected memory limit, the replay stops. Each freshly checked object stays in the same build directory. The final audits cover all 64 blocks and the physical theorem, and the workflow preserves its measurements on an early stop.

## How the 31-prime certificate covers the domain

Multiplying both components by the same unit allows a largest nonzero-residue entry of the smaller profile to occur at index 1. Ties are retained. This gives 105 choices for the total antipodal weight and that entry. The resulting trees contain 3,703,964 normalized words. A word encodes a profile using base 32. Its partner must be its multiplicative inverse modulo \(32^{31}-1\), in the standard residue range. A common divisor greater than one proves that no inverse exists. For the other words, Lean verifies one inverse for a product of words and recovers the individual inverses from it. It then applies the physical rotation bound.

The certificate has 64 modules of terminal branches. At every internal node, Lean requires proofs for every permitted next digit. The complete module joins the 105 roots and applies the physical reduction. The generator supplies the finite data and proof terms. Lean checks them with kernel reduction. The planted order-18 case passes the same leaf test used to reject the larger cases. An altered partner and the listed negative controls fail it. [Leaf controls](LeafControls020.lean) · [Proof of complete coverage](OneOverlap31Complete.lean)

To reproduce the generated source text under Python 3.10 or later, run `python3 -B checks/generate31.py OUTPUT_DIRECTORY` from the problem directory. Compare its 66 Lean files with the corresponding files in `formal/` and its partition manifest with [partition31.json](../checks/partition31.json). The independent C program uses a different inversion and checks the full labeled domain.

## Pinned source provenance

`Relative.lean` comes from the tagged Problem 007 source and is byte-identical to the copy included in the Problem 014 source release. `BasisSpan014.lean` comes from the verified source ZIP of the tagged Problem 014 release. The [pin manifest](upstream/pin.json) records each original repository path, release tag, commit and file hash. [Problem 007 release](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0) · [Problem 014 release](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-242-v1.0.0)

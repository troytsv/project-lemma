# Replaying the two-coset results

The source release contains the Lean proofs, their two independently stated theorem contracts, the referee statement file, and the Python checks. Run the commands from the problem directory within the repository or extracted source archive. The repository referee and publication helpers must be present at their original relative paths.

## Polygon witnesses and quotient profiles

```sh
python3 -B checks/check_witnesses.py
python3 -B checks/check_profiles.py
```

The polygon check composes explicit vertex permutations. It checks both possible orientations of the order-50 basis, the published order-98 control, and single-element deletions of each witness. The quotient-profile check tests the numerical profile independently of the Lean proof.

## Lean kernel and theorem contracts

Use Lean 4.36.0 and its matching Lake executable.

```sh
cd formal
python3 -B replay.py --sources-only
lake exe cache get $(python3 -B replay.py --cache-modules)
python3 -B replay.py
```

Supply `--packages /path/to/.lake/packages` to use existing checkouts and compiled dependencies, and `--lean /path/to/lean` to select the executable. The replay checks package revisions against the Lake manifest and verifies the two upstream Lean sources against their pinned release SHA-256 hashes. It rebuilds all 11 local and pinned proof modules into a fresh temporary directory. Each module uses a separate Lean process with one worker and strict warnings.

| Claim | Theorem | Specification |
| --- | --- | --- |
| Physical two-coset exclusion | `Two020.no_two_cosets` | `Spec020.exclusion` |
| Sharp example at five | `Two020.exists_two_coset_basis_five` | `Spec020.five` |

The publication gate requires each theorem to have the exact type of its specification and checks axioms transitively on both sides. The referee audit then checks every kernel declaration in all 11 modules and the two linked propositions in [Statement.lean](../Statement.lean). Both gates allow only `propext`, `Classical.choice` and `Quot.sound`. The workflow checks its audit receipt against the checkout commit and uploads it as the `referee-audit` artifact.

## Pinned source provenance

`Relative.lean` comes from the tagged Problem 007 source and is byte-identical to the copy included in the Problem 014 source release. `BasisSpan014.lean` comes from the verified source ZIP of the tagged Problem 014 release. The [pin manifest](upstream/pin.json) records each original repository path, release tag, commit and file hash. [Problem 007 release](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-v1.0.0) · [Problem 014 release](https://github.com/troytsv/project-lemma/releases/tag/dihedral-difference-bases-242-v1.0.0)

# Does the named proof match the printed statement?

The 27 December 2026 check matched all 14 original statements and rejected all 14 altered types for Papers 003, 006, 009 and 010. Each test keeps the original theorem and changes one detail in its proposed type. For example, Paper 009 claims that the longest zebra path on a 5 × 11 board visits 54 squares. Lean accepts the named proof for 54 and rejects the same proof for 55.

**The dated record leaves Paper 012 pending.** On Windows, rebuilding the original `EightMask.lean` exceeded first a 6 GiB and then a 10 GiB limit. The [first Linux run](https://github.com/troytsv/project-lemma/actions/runs/52182514294/job/161363090940) built all 30 proof modules and the statement sheet. The first baseline passed, then the checker stopped on an unexpected diagnostic for `six-points`. The log did not retain Lean's message. These attempts earn no credit for any of the 14 changes in Paper 012.

A local test on the original declarations reproduced the same checker failure. Lean reached its default recursion limit on the assignments for `six-points` and `triple-incidence`. For those two assignments, the checker uses the recursion depth of 50,000 from `NearDesign.lean` in both files. All propositions, substitutions and acceptance tests stay the same.

For `even-cyclic-hosts`, the last entry in the second list changes from 1363 to 1365. The checker first compares the unmodified theorem type with all four propositions in the kernel. Only for the final assignment in each file does it tell the elaborator to leave the shared list membership function `List.elem` folded. This avoids an expensive expansion. The original assignment must still succeed. A mismatch alone cannot pass the test if the unrestricted kernel comparison fails or finds the types equal.

The [original checker](https://github.com/troytsv/project-lemma/blob/d0f6ae7bf919196e3cee1911750a14e504666b78/tools/verification/statements-20261227/check.py) produced the four successful records in [results.json](results.json). Its SHA-256 is `3fc48ae9ce63494471edddb2f779c3aacab765815078db942a0e5a4f27866847`. The revised checker generates identical Lean inputs for those four papers.

A rejection means that this proof does not have the changed type up to Lean's definitional equality. The changed claim might have another proof. These tests do not certify the prose of a paper, settle any open case, or repeat the publication audits of axiom dependencies.

## Reproduce one paper

Use Python 3.10 or newer, Git, the Lean 4.36.0 executable and the already built upstream packages specified in [pins.json](pins.json). The papers share the same package revisions. Pass the **actual Lean binary**, e.g. the path from `elan which lean` in the pinned environment. The checker validates its version and commit and each upstream checkout's HEAD. It trusts the local dependency build. Use a clean pinned environment prepared as in the paper's verification instructions. The checker installs nothing.

From this folder, replace the three paths with local paths and choose a new output folder.

```sh
python3 -I -B check.py 009 --source /path/to/zebra-paths-v1.0.5 --packages /path/to/.lake/packages --lean /path/to/bin/lean --work /path/to/new-output-009
```

On Windows, the corresponding Git form is

```powershell
py -3 -I -B check.py 009 --repo 'C:\path\to\project-lemma' --packages 'C:\path\to\.lake\packages' --lean 'C:\path\to\bin\lean.exe' --work 'C:\path\to\new-output-009'
```

Both input forms work on either platform. `--source` points to the extracted directory containing `problems/`. `--repo` reads objects at the recorded proof commit, regardless of the checked-out branch. The commit must already be available locally. Choose one of `003`, `006`, `009`, `010`, `012`. Keep the three digits. For the example, the last line should read

```text
PASS 009 4 original statements and 4 changed types
```

## What counts as a pass

1. Check the SHA-256 inventory of the formal Lean sources, `Statement.lean` and `formal/theorem-contracts.json`. Its input is the UTF-8 concatenation, sorted by repository path, of the lowercase file digest, two spaces, path with forward slashes and LF. Each paper builds into a fresh directory, one Lean process at a time.
2. Apply the literal `[old, new]` substitution in [changes.json](changes.json) once, using the claim ID in the theorem contracts. Some contracts name a definition. For those, the third field supplies its full proposition. The checker also verifies this expansion against the named proof before crediting a change.
3. Elaborate the original and changed propositions as `Prop`. Look up the actual theorem declaration. Require `Lean.Kernel.isDefEq` to return true for the statement sheet, contract and starting proposition, and false for the changed proposition. An exception fails the check.
4. In each baseline file Lean must accept the proof at all three original types. A companion file changes the final proof assignment for each claim in the batch. Only a type mismatch at that precise proof token, naming the proof and expected changed target, counts. A syntax error, timeout, missing diagnostic or unrelated error fails the check.

The output directory retains both Lean files and their diagnostic logs for every batch. For Paper 012 the checker preserves the original split of finite computations across declarations. The proposed test groups have sizes 4, 1, 2, 2, 3 and 2. The positive-error control changes the lower endpoint from 6 to 7. Error zero remains an alternative in the original gap statement.

For each successful batch, the recorded baseline and altered SHA-256 values cover the corresponding generated UTF-8 `.lean` files with LF line endings. The message digest covers the local altered diagnostic stream. A claim’s `changed_sha256` covers the UTF-8 proposition after substitution, without added parentheses or a trailing newline. The `line` locates the tested proof assignment in both files. The dated record uses the same generated Lean inputs for the two staged checks (009 and 003) and the two end-to-end command runs (006 and 010).

See [results.json](results.json) for the dated comparison by claim and [pins.json](pins.json) for the corresponding releases, proof revisions, source archives and PDF hashes.

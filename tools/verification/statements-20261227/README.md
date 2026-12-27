# Which statements did Lean check?

On 27 December 2026, Lean 4.36.0 accepted 28 original proof assignments and rejected the same 28 proofs at altered types. For example, the proof in Paper 009 works for 54 visits on a 5 × 11 board and fails at 55. A rejection concerns the named proof. The changed claim could have another proof. These supplementary tests do not check the prose, settle open cases or repeat the publication audits of axiom dependencies.

| Paper | Edition tested | Platform | Original matches | Changed types rejected |
| --- | --- | --- | ---: | ---: |
| 003 | 1.0.5 | Windows | 3 | 3 |
| 006 | 1.0.5 | Windows | 5 | 5 |
| 009 | 1.0.5 | Windows | 4 | 4 |
| 010 | 1.0.4 | Windows | 2 | 2 |
| 012 | 1.0.5 | Linux | 14 | 14 |

[Results by statement](results.json) link each tested edition to its proof revision. [Source and dependency pins](pins.json) give the Lean and package revisions, statement inventory, source, PDF and archive digests. A later edition can cite the tested edition when it retains the same proof and statement inventory.

## Evidence and earlier attempts

The [Windows record](https://github.com/troytsv/project-lemma/blob/d0f6ae7bf919196e3cee1911750a14e504666b78/tools/verification/statements-20261227/results.json) supplies the four Windows rows unchanged. The [original checker](https://github.com/troytsv/project-lemma/blob/d0f6ae7bf919196e3cee1911750a14e504666b78/tools/verification/statements-20261227/check.py) records the method. The build and comparison ran separately for 003 and 009 and together for 006 and 010. The revised checker generates the same Lean inputs for these four papers.

For 012, the Windows builds of `EightMask.lean` exhausted the 6 GiB and 10 GiB limits before comparison. The [first Linux job](https://github.com/troytsv/project-lemma/actions/runs/52182514294/job/161363090940) built the proof and passed the first baseline, then stopped on an unexpected diagnostic for `six-points`. Its log did not retain Lean's message. None of these attempts contributes to the counts.

The [successful Linux job](https://github.com/troytsv/project-lemma/actions/runs/52186925646/job/161377355670) used this [workflow](https://github.com/troytsv/project-lemma/blob/157fe7d3ae6df3f48f5f069eb757420ff0cabc68/.github/workflows/statement-controls.yml) and [revised checker](https://github.com/troytsv/project-lemma/blob/157fe7d3ae6df3f48f5f069eb757420ff0cabc68/tools/verification/statements-20261227/check.py) on [the original proof](https://github.com/troytsv/project-lemma/tree/debb65bd08e84fb951c21b0843badb8411fd8162/problems/012-simple-four-design). The six batches contain 4, 1, 2, 2, 3 and 2 statements. The copy of `results.json` in the workflow's input commit predates the job. The combined record here includes its results.

In both the original and altered sheets the revised checker uses the recursion depth of 50,000 from `NearDesign.lean` for the last assignments of `six-points` and `triple-incidence`. For `even-cyclic-hosts` it leaves `List.elem` folded during the final assignment only. The last list entry changes from 1363 to 1365. The unrestricted kernel comparisons run before this adjustment. A surface mismatch alone cannot pass.

## Reproduce a comparison

Use Python 3.10 or newer, Git, the actual pinned Lean binary and clean, already built packages as described in the paper's verification instructions. The checker validates the binary version and commit and the dependency checkouts. It trusts the local dependency builds and installs nothing.

From this directory, supply local paths and a new output directory. The Git form reads the recorded proof commit, which must already be available locally.

```sh
python3 -I -B check.py 012 --repo /path/to/project-lemma --packages /path/to/.lake/packages --lean /path/to/bin/lean --work /path/to/new-output-012
```

Alternatively, use the extracted source root containing `problems/`. Both input forms work on either platform.

```powershell
py -3 -I -B check.py 009 --source 'C:\path\to\zebra-paths-v1.0.5' --packages 'C:\path\to\.lake\packages' --lean 'C:\path\to\bin\lean.exe' --work 'C:\path\to\new-output-009'
```

Use a three-digit paper number from the table. For 012 the expected last line is `PASS 012 14 original statements and 14 changed types`.

1. The checker hashes the formal Lean sources, `Statement.lean` and `formal/theorem-contracts.json`. It hashes the UTF-8 list of lowercase SHA-256 digests followed by two spaces, the repository path with forward slashes and LF, sorted by path. It rebuilds the paper in the new directory.
2. For each claim ID it applies the [literal edit](changes.json) once. A third field expands a named proposition before editing. For the positive cyclic error in 012, the edit raises 6 to 7 and leaves the zero alternative intact.
3. Lean elaborates both propositions. The kernel must find the named proof's type definitionally equal to the statement sheet, contract and starting proposition and unequal to the changed proposition.
4. All three original assignments must pass. The altered sheet must report exactly the intended proof token and changed target for each mismatch. Syntax errors, timeouts, missing or extra errors and failed kernel comparisons earn no credit.

The top-level input hashes identify the files in this directory. The Windows entry preserves the original inputs and result digest. Sheet hashes cover UTF-8 with LF endings. Each `changed_sha256` hashes the edited proposition without added parentheses or trailing newline. Each line number identifies the assignment in both sheets. Windows message hashes cover the local altered diagnostic stream. Linux message hashes cover the workflow's normalized JSON lines with filenames reduced to basenames.

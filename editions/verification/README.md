# Verification receipts

The [verification page](https://troytsv.github.io/project-lemma/verification/) displays one row for the latest release of each paper. Open a row for its scope, exclusions, exact Lean propositions and evidence. A statement can be a lemma, a definition check or one part of a printed theorem. Counts measure entries in the formal inventory.

## Read or reuse the data

[The index](../../docs/verification/index.json) lists the SHA-256 of each [receipt](../../docs/verification/receipts/) and of the [edition history](../../docs/verification/history.json). Resolve paths relative to the index. Compare hashes against the original UTF-8 bytes before parsing. Pin a Git revision of the site for a stable snapshot. These are ordinary checksums. They identify the data that was published and carry no digital signature or referee endorsement.

Schema 1 uses the release tag to identify a paper version. Within a receipt, pair the tag with the claim ID. An ID can recur in another paper or edition.

| Field | Interpretation |
| --- | --- |
| `number`, `title`, `tag`, `published`, `links` | The edition and its public sources |
| `release_commit`, `proof_revision`, `basis` | The tagged manuscript and the revision supplying the proof. A revised article may use an earlier unchanged proof. |
| `pdf_sha256`, `archive` | The paper and the source ZIP from that release. The ZIP digest covers the complete archive. |
| `pins` | The Lean toolchain and file digest, plus the mathlib revision and manifest digest where recorded. Some papers share a toolchain. |
| `contracts` | Path, hash and URL of the main inventory. Each claim has an ID, a Lean name and the expected type. When present, `contracts.additional` lists separately checked inventories in the same format. The statement count includes their claims. |
| `hosted` | A successful GitHub Actions attempt, its workflow revision and its job IDs, names and results. |
| `records` | Sources for the proof run, the publication or its predecessor, and identified test inputs. A list of test inputs alone says nothing about whether they ran. |
| `evidence` | The editor's account of what is proved, the boundaries of the proof, which checks ran and which reviews are on record. Follow the pinned sources to evaluate the account. |

Paper 038 has 67 main statements and 44 additional statements. The generator matches each extra `checks/*/spec.json` to its pinned digest, imports and positive gate report. Repeated checks at different universe levels do not increase the statement count. Count comparisons separately from distinct declarations. Two verification groups may check the same declaration.

History includes every published edition, its release and asset digests, and a proof revision and run link where established. Older editions can have a run without a detailed receipt. A workflow from an earlier period may have checked fewer things. Only entries with a `receipt` field carry that edition’s full assessment. The original releases remain unchanged.

## Add an edition

After the normal release audit, fetch the release tags in the public checkout. From its root, create the assessment once. Substitute the actual release tag for `TAG`.

```sh
python tools/skills/project-lemma-publication/scripts/verification_receipts.py --prepare TAG
```

The draft in this directory contains the tag, inventory digest and available supporting paths. The command refuses to overwrite an existing review. Use the paper, public verification notes and exact attempt to fill the six reader-facing fields. State the proved claim and limits in `scope` and `outside`. Describe the build, kernel, negative controls and review separately. Check the source links, including an actual file from this paper at its proof or release revision. Keep any private discussions out of the assessment.

* Set `build_kind` to `fresh` for a clean project build, `supplemental` for the documented recovery of Paper 002, `documented` for another described build or `unknown` when the source is silent. Using pinned libraries is compatible with a clean project build.
* Use `kernel_kind` values `lean`, `lean-replay` for an additional replay through Lean itself, `second-partial` or `second-full` for the stated coverage of a separate implementation, or `unknown`. Describe any limitation, including a proof check that used an earlier source.
* Use `controls_kind` = `observed` only for a recorded negative test with the expected outcome. Give a positive `control_count` for the specified tests when known. Otherwise leave the count null. Use `unknown` for unreported checks. Scope the count explicitly when tests differ.
* Use `review_kinds` = `[]` when unreported. Record only supported categories among `ai`, `external-ai`, `human` and `peer`. Distinguish manuscript review from checking a proof or moderating a submission. The dashboard adds `external-ai` automatically for a paired review. That label requires the supplement below.

### Attach a paired review

For independent reviews by two model families, the editor checks coverage of the mathematics, evidence and rendered pages and resolves material findings. Inspect minor corrections against the reviewed PDF. Renew the review for new claims, substantial proof changes or redesigns.

After the release audit, use the public export (`BINDING.json`) containing the final `pdf_sha256` and `review`, and the saved `audit_release.py` output for this tag (`AUDIT.json`). Substitute the paths to both files. Run once from the public repository root before site generation.

```sh
python tools/skills/project-lemma-publication/scripts/verification_receipts.py --bind-review TAG --review BINDING.json --audit AUDIT.json
```

This binds the review to the release, proof revision, inventory, PDF and source archive in `editions/verification/supplements/TAG.json`. It refuses to overwrite an existing file. Reuse a match. Reconcile discrepancies separately, preserving other checks. Keep reports private.

Read `supplement.review.continuity` in the receipt. With `same-pdf` the reviewed and published PDF hashes match. With `checked-editorial-edits` the hash and page count in the review describe the earlier PDF. The editor checked the changes locally.

### Generate and check the site

Follow the [site procedure](../../tools/skills/project-lemma-publication/references/release.md#public-landing-pages). The normal generator produces all current receipts, the indexes, the page and its links together. The offline check uses the same captured release and workflow inputs. Inspect the generated row against the paper before delivery. Preserve prior receipt files when issuing a new tag. Keep corrections to an existing assessment in version control. No additional Lean run is required to display existing evidence.

When a new edition replaces an older one, the generator checks the older receipt against the digest in the committed history before carrying it forward. If the file is missing or changed, compare it with the last published copy. Changing a local index cannot establish what was previously issued. The article link follows the current edition. Use the tagged PDF and proof links to inspect the earlier one.

The initial backfill uses two small sets of public workflow observations. `legacy-attempts.json` retains job records for earlier proofs. `earlier-runs.json` identifies historical checks absent from the older edition records. Paper 002 records both the failed original workflow and the successful supplemental attempt. Its workflow revision differs from the source it checked.

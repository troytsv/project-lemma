# Problem 013 publication record

Version 2.0.0 adds universal intersection restrictions to the original affine-host obstruction. The unrestricted existence question and independent human peer review remain open.

## Version 3.0.0 candidate, 2 December 2026

The candidate adds at least 735 useful unordered bisections, at least 200 unordered adjacent pairs of those bisections, and an analytic exclusion of one specified `00/00` adjacent-cut profile. The public scope is the physical theorem inventory. The prior affine-host and intersection results remain part of the preprint. [Candidate manuscript](paper/paper.pdf) · [Theorem contracts](formal/theorem-contracts.json) · [Prior-work comparison](PRIORITY.md)

The candidate awaits verification of the extracted source archive, hosted CI for the exact candidate revision, and public release checks. Independent human peer review and unrestricted existence remain open. The source distribution and checks are described in the [formal verification instructions](formal/VERIFICATION.md).

## Verified release 2.0.0

The [named hosted workflow](https://github.com/troytsv/project-lemma/actions/runs/46933643146) passed all three jobs at tagged commit [67a458d7e535](https://github.com/troytsv/project-lemma/commit/67a458d7e535e522852f1dce903a0aa0249c8c92). The extracted archive rebuilt 83 Lean modules, passed 45 literal contracts and transitive axiom audits, and rejected 4 altered contracts. It also reproduced the PDF and bibliography byte for byte.

The independent checks reproduced the affine hosts and the parity obstruction. A separate check reconstructed the index-ten design and verified the residual identity for all 141,960 entries across 1,820 choices of four roots. It rejected both altered constants.

The [public release](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v2.0.0) has three assets. Anonymous downloads matched the published hashes, and all 168 ZIP entries matched the tagged distribution. [Release receipt](publication-actions/v2.0.0.github.release/outcome.json)

| Asset | SHA-256 |
|---|---|
| `SHA256SUMS.txt` | `d44d30975f28c80047013eddfcbd7fc494de8d12eb8c454e2d78c25cff9022ed` |
| `simple-three-design-v2.0.0-sources.zip` | `3aacc0631c08bd0d831ebdeefd17206d9849fd825c2196eb85ab8b625736972e` |
| `simple-three-design-v2.0.0.pdf` | `a5931634cd8796c933572b81bb91b8c74ff29d7a537e1eee5dc170800cbed66b` |

Version 1.0.0 reports the affine-host halving obstruction. The unrestricted existence question is open. The tagged source records the candidate before its hosted checks. The release receipt and links are recorded on the default branch after publication. Independent human peer review is pending.

## Verified release 1.0.0

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46903421277) passed at tagged commit [`e618191aa07e`](https://github.com/troytsv/project-lemma/commit/e618191aa07e31595cf119a4c45b4788ddc7bf6b). The extracted source archive reproduced the PDF and bibliography byte for byte, rebuilt 71 Lean modules and passed 34 result contracts and two altered-host contracts with the standard axioms. All 3 deliberately altered statements were rejected.

Independent physical checks reproduced the 143 block orbits, all 10,153 orbit pairs, 12 host equivalences and the 25-triple witness from the paper. The corrupted data controls failed as expected.

On Windows, set `PYTHONUTF8=1` when redirecting the replay to a log so the altered-contract diagnostics print correctly.

An anonymous audit matched the three public assets and all 153 source ZIP entries to the tagged tree. [Release](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v1.0.0) · [Tagged proof](https://github.com/troytsv/project-lemma/tree/simple-three-design-v1.0.0/problems/013-simple-three-design/formal) · [Verified action record](publication-actions/v1.0.0.github.release/outcome.json)

| Asset | SHA-256 |
| --- | --- |
| simple-three-design-v1.0.0.pdf | `d1f02291e2716611621742bdd316dfc706367106a15dc8cbe795b80379df47e3` |
| simple-three-design-v1.0.0-sources.zip | `d35f1a04198ffbcffd62711cd494a778353670b4d63826aa333f48c9d44acda5` |
| SHA256SUMS.txt | `efeb9b8d5eb0dbc0afea8e4ea4cc69efc73d67fc8e71a85dcd1df6823e2eea82` |

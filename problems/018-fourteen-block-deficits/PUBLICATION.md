# Publication record

## Version 5.0.5 · 28 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.5/fourteen-block-deficits-v5.0.5.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.5/fourteen-block-deficits-v5.0.5-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.4)

The abstract now states the interval result and the first order requiring fifteen blocks separately. At capacity 16 the interval contains only 53, which already requires fifteen blocks. The verification note points to the five archived covers.

Gemini Neon and OpenAI Codex reviewed v5.0.4 independently. The theorems and Lean proofs are unchanged.

[Lean sources at 4a8fc64e5a10](https://github.com/troytsv/project-lemma/tree/4a8fc64e5a10a3cab368c5544b9fed0290aaa6f5/problems/018-fourteen-block-deficits/formal) · [Earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49027731840/attempts/1)

## Version 5.0.4 · 19 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.4/fourteen-block-deficits-v5.0.4.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.4/fourteen-block-deficits-v5.0.4-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.3)

The new figure compares two incidence patterns one label at a time. The tables identify the rounding tests and the earlier construction. The guide points to the construction on page 9. The results and Lean proofs are unchanged from v5.0.3.

## Version 5.0.3 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.3/fourteen-block-deficits-v5.0.3.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.3/fourteen-block-deficits-v5.0.3-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.2)

This edition standardizes theorem and proof typography, verification notes and references. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 53 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/4a8fc64e5a10a3cab368c5544b9fed0290aaa6f5/problems/018-fourteen-block-deficits/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49027731840/attempts/1).

## Previous publication record

## Version 5.0.2 · 13 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.2/fourteen-block-deficits-v5.0.2.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.2/fourteen-block-deficits-v5.0.2-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.1)

This edition shortens the closing credit and links the paper to its release. The mathematical results are unchanged. The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare the proof inputs and 53 statements with the preceding edition and rebuild the manuscript. The [verified proofs](https://github.com/troytsv/project-lemma/tree/4a8fc64e5a10a3cab368c5544b9fed0290aaa6f5/problems/018-fourteen-block-deficits/formal) retain their [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49027731840/attempts/1).

## Previous publication record

## Version 5.0.1 · 12 December 2026

[Paper](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.1/fourteen-block-deficits-v5.0.1.pdf) · [Source archive](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.1/fourteen-block-deficits-v5.0.1-sources.zip) · [Previous edition](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.0)

This edition revises the exposition and typography. The mathematical claims are unchanged. The proof inputs match [revision 4a8fc64e](https://github.com/troytsv/project-lemma/tree/4a8fc64e5a10a3cab368c5544b9fed0290aaa6f5/problems/018-fourteen-block-deficits/formal) from the [earlier Lean verification](https://github.com/troytsv/project-lemma/actions/runs/49027731840/attempts/1). The [edition checks](https://github.com/troytsv/project-lemma/blob/main/editions/README.md) compare sources and statements and rebuild the manuscript. They reuse the earlier Lean results.

## Earlier record

## Version 5.0.0 · 12 December 2026

This edition resolves the thirteen capacities left by version 4.0.1. [Theorem 1](paper/paper.pdf) determines the fourteen-block maximum for every $k\ge7$ and the transition to fifteen blocks for $k\ge13$ with $13k<4v$ and $3v\le10k$. The first order requiring fifteen is $T(k)+1$ for $k\ge13$. The least threshold of six for the maximum uses $C(16,5,2)=C(19,6,2)=15$ from [Gordon and Stinson](https://dmgordon.org/papers/hcd.pdf#page=4). The [formal implication](formal/Mills018/Completion/Historical.lean) takes both statements as hypotheses.

The [verification guide](formal/VERIFICATION.md) covers all 53 contracts and the independent construction checks. The [prior-work comparison](solution/PRIORITY.md) identifies the earlier results and designs. This preprint has not undergone independent human peer review. The previous releases below retain their original statements and artifacts.

[Version 5.0.0](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v5.0.0) was published at [4a8fc64e5a10](https://github.com/troytsv/project-lemma/commit/4a8fc64e5a10a3cab368c5544b9fed0290aaa6f5). The [covering checks, manuscript build and Lean replay](https://github.com/troytsv/project-lemma/actions/runs/49027731840) and the [statement inventory](https://github.com/troytsv/project-lemma/actions/runs/49027731753) passed on that commit. The audit covered 56 proof modules and 1,295 declarations. All 53 statement contracts passed and eleven altered statements were rejected. The [PDF](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.0/fourteen-block-deficits-v5.0.0.pdf), [source ZIP](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.0/fourteen-block-deficits-v5.0.0-sources.zip) and [checksums](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v5.0.0/SHA256SUMS.txt) matched the tagged source on anonymous download. [Verification record](publication-actions/v5.0.0.github.release/outcome.json)

## Version 4.0.1 · 11 December 2026

The manuscript puts the effective cutoff theorem first, works through capacity 111 and gives a map of the proof. The mathematical results, Lean proofs and certificates match v4.0.0. Independent human peer review is pending.

The [three hosted checks](https://github.com/troytsv/project-lemma/actions/runs/48883986069) passed at [the tagged commit 38ef123c8d5e](https://github.com/troytsv/project-lemma/commit/38ef123c8d5ea953059833dd44aeb2782e4ae317). The public PDF and source archive matched the tagged files and their checksums. [Release](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v4.0.1) · [PDF](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v4.0.1/fourteen-block-deficits-v4.0.1.pdf) · [Verification record](publication-actions/v4.0.1.github.release/outcome.json)

## Version 4.0.0 · 2 December 2026

At capacity 111, the exact fourteen-block maximum is 363 and the covering number on 364 points is 15. The new stability proof lowers the sufficient cutoff from 112 to 91 and removes capacity 111 from the previous list, leaving thirteen maximal tests. The fifteen-block construction comes from the published ratio family at scale 37. [Version 4.0.0 manuscript](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v4.0.0/fourteen-block-deficits-v4.0.0.pdf) · [Guide](GUIDE.md) · [Exact theorem inventory](formal/theorem-contracts.json)

### Verified version 4 release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46889584181) passed at tagged commit [`2a3fde1f6717`](https://github.com/troytsv/project-lemma/commit/2a3fde1f6717f552fce8d69b41098172d75332aa). The extracted source archive reproduced the manuscript PDF and bibliography byte for byte and passed all 28 exact theorem contracts and transitive-axiom audits. The independent covering check expanded the physical 15-block construction and checked every pair. The prior conventional replays and the inherited exact contracts also passed.

An anonymous audit checked all three public assets, their digests, and all 131 source ZIP entries against the tagged tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v4.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/fourteen-block-deficits-v4.0.0/problems/018-fourteen-block-deficits)

| Asset | SHA-256 |
| --- | --- |
| fourteen-block-deficits-v4.0.0.pdf | `ea3dcf781031800db166db39c34973bd05387e0788a89a8393f1c6e5d279243a` |
| fourteen-block-deficits-v4.0.0-sources.zip | `5f50bba2abdc4a3be5667786f34774efc1ffccb8e430b5bdbde31251b41a10e2` |
| SHA256SUMS.txt | `79434c06dc8185cdce1f10e176ad2711554db90681b9b5f4382ead73999a80da` |

## Version 3.0.0 · 2 December 2026

The new stability proof uses degree counting at eleven four-edges and an outside-pair packing obstruction at twelve. The sufficient cutoff drops from 364 to 112. Fourteen tests, down from 48, determine the least threshold together with the classical small cases. The constructions and modular inequality of the earlier versions still apply. [Version 3 manuscript](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v3.0.0/fourteen-block-deficits-v3.0.0.pdf) · [Version 3 physical theorem and finite tests](https://github.com/troytsv/project-lemma/blob/fourteen-block-deficits-v3.0.0/problems/018-fourteen-block-deficits/formal/Mills018/Threshold/Sharper.lean)

### Verified version 3 release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46823906322) passed at the tagged commit [`44c2a2a830a2`](https://github.com/troytsv/project-lemma/commit/44c2a2a830a2757c22ab5337c84428e2aad8ebe2). A separate program checked all 9,002 compatible incidence masks and expanded 63 labelled coverings, checking 1,017,363 unordered pairs. A fresh build of the extracted source archive reproduced the manuscript PDF byte for byte and passed all 21 theorem contracts and axiom audits across 39 Lean modules. The threshold checker also verified the structural estimates, the historical finite reduction and 38 expanded coverings. The independent strengthened check verified the 14 surviving test capacities, the degree margins and the floor-preserving replications.

An anonymous download verified the PDF, source ZIP and checksum manifest against the tag. Every source ZIP entry matched the tagged Git tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v3.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/fourteen-block-deficits-v3.0.0/problems/018-fourteen-block-deficits)

| Asset | SHA-256 |
| --- | --- |
| fourteen-block-deficits-v3.0.0.pdf | `955b49ab7f77355a4f8991e1fbc741e2cb858a08f4c7ed9e83beb85a61027e58` |
| fourteen-block-deficits-v3.0.0-sources.zip | `d9659ca035e7ebc1484c537236ba63a4ce04cafb2a1499dd75afa86848e212c6` |
| SHA256SUMS.txt | `66112925864d4a4337f534c50af10f6568c2d5ea66b5234689459f8e4491f7cc` |

## Version 2.0.0 · 1 December 2026

The formula gives the maximum at every capacity at least 364. All its orders are attainable from capacity six. A quantitative Barker-copy theorem and point replication reduce the least threshold to 48 finite upper-bound tests together with the published covering numbers at capacities five and six. The paper spells out the four progressions and the distinction between the cited small values and the Lean-checked reduction. [Version 2 manuscript](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v2.0.0/fourteen-block-deficits-v2.0.0.pdf) · [Formal verification](https://github.com/troytsv/project-lemma/blob/fourteen-block-deficits-v2.0.0/problems/018-fourteen-block-deficits/formal/VERIFICATION.md)

### Verified version 2 release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46764855604) passed at the tagged commit [`2ce18862f18a`](https://github.com/troytsv/project-lemma/commit/2ce18862f18a06b26d31c350df4eb76985f9b0c2). A separate program checked all 9,002 compatible incidence masks and expanded 63 labelled coverings, checking 1,017,363 unordered pairs. A fresh build of the extracted source archive reproduced the manuscript PDF byte for byte and passed all thirteen theorem contracts and axiom audits across 38 Lean modules. The threshold checker also verified the structural estimates, 48 test capacities and 38 expanded coverings.

An anonymous download verified the PDF, source ZIP and checksum manifest against the tag. Every source ZIP entry matched the tagged Git tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v2.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/fourteen-block-deficits-v2.0.0/problems/018-fourteen-block-deficits)

| Asset | SHA-256 |
| --- | --- |
| fourteen-block-deficits-v2.0.0.pdf | `2a0ee01656ff9c6452b8204f5f7db7463eb2f38f065d4c5364b4140a67bd4973` |
| fourteen-block-deficits-v2.0.0-sources.zip | `ed8de47d982443af316230b5a001d9e0da5f78853962069cf7c5b9eae54de3fc` |
| SHA256SUMS.txt | `8219f5d460380d01a1db69201c43b1f1dddc0ee1def979a4f481162384652360` |

## Version 1.0.0 · 1 December 2026

*An Exact Eventual Formula for Pair Coverings with Fourteen Blocks*, by Troy Valiyaparampil, determines the eventual maximum number of pair-covered points at each integer block capacity. It gives a construction for every capacity at least 21 and a matching upper bound for all sufficiently large capacities. Four Lean contracts cover the physical maximum, the construction, the uniform Barker-copy implication and the modular inequality. The paper credits the prior slope, extremizer classification and known constructions. [Original manuscript](https://github.com/troytsv/project-lemma/releases/download/fourteen-block-deficits-v1.0.0/fourteen-block-deficits-v1.0.0.pdf) · [Proof and replay](https://github.com/troytsv/project-lemma/blob/fourteen-block-deficits-v1.0.0/problems/018-fourteen-block-deficits/formal/VERIFICATION.md) · [Historical scope](https://github.com/troytsv/project-lemma/blob/fourteen-block-deficits-v1.0.0/problems/018-fourteen-block-deficits/solution/PRIORITY.md)

## Verified public release

All three [hosted verification jobs](https://github.com/troytsv/project-lemma/actions/runs/46755511945) passed at the tagged commit [`c1fa178daf25`](https://github.com/troytsv/project-lemma/commit/c1fa178daf2574e508fd904db66b9d507798fd63). A separate program checked all 9,002 compatible incidence masks and expanded 63 labelled coverings, checking 1,017,363 unordered pairs. A fresh build of the extracted source archive reproduced the manuscript PDF byte for byte and passed all four theorem contracts and axiom audits across twenty-six Lean modules.

An anonymous download verified the PDF, source ZIP and checksum manifest against the tag. Every source ZIP entry matched the tagged Git tree. [Published release](https://github.com/troytsv/project-lemma/releases/tag/fourteen-block-deficits-v1.0.0) · [Tagged source](https://github.com/troytsv/project-lemma/tree/fourteen-block-deficits-v1.0.0/problems/018-fourteen-block-deficits)

| Asset | SHA-256 |
| --- | --- |
| fourteen-block-deficits-v1.0.0.pdf | `1b76575126fc1303504c702c9e2db53455ae2b3cb9237ae5635b8c8f752632c3` |
| fourteen-block-deficits-v1.0.0-sources.zip | `a50ddbe895aaca6ac06a9d5f44df97fc10c1f97ee585f0c5a59df20f4d4c7399` |
| SHA256SUMS.txt | `bd41be4ae8877b750515fbfc295f3cefa3a72056e8cf871fe7f7fa3e5809fbd8` |

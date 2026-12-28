# Sources and licenses

## Covering data

The 44-person covering at capacity 13 is the construction of **Jan de Heer and Steve Muir (2010)**. The source is Daniel Gordon’s [La Jolla Covering Repository, version 1.2.1, entry C(44,13,2)](https://zenodo.org/records/24119701). The data are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

[The exceptional construction](formal/C16Data.lean#L27) transposes the sixteen lists of points into one binary incidence mask per point. The points keep their original order, with point 1 numbered 0 in the checks. The list of distinct masks is also given. These are changes of format. The original data license applies to this material.

The ordinary constructions use the plane, matchings and complements in [Koch, Part I](https://hexagonmath.org/2612.08755v1). [C16Data.lean](formal/C16Data.lean) specifies the incidence patterns, the starting lists and the 93-point extension. Equal masks represent different people.

## Code

The [Project Lemma license](../../LICENSE) covers the project code. The compilation and evidence scripts adapt the replay procedure for [Paper 039](https://github.com/troytsv/project-lemma/blob/latin-rectangle-cutoff-v1.0.0/problems/039-latin-rectangle-cutoff/formal/replay.py). The proofs use Lean 4.36.0 and the [pinned upstream libraries](formal/lake-manifest.json). The archive relies on those libraries as dependencies and includes no compiled library objects.

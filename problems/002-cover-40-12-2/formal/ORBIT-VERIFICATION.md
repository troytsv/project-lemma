# Marked-layout certificate verification

An unrestricted fifteen-block cover yields a physical sample at one of sixteen
markings. Each marking specifies the order of five rank-four incidence patterns
and which of them occur twice. Case identifiers below start at zero. The first
four cases have four doubled patterns, the next six have three, and the last six
have two. The reduction keeps all copies of the doubled patterns when choosing
twenty points from any larger low-rank population.
[Physical sample theorem](TwentySampleModel.lean) · [Finite reduction and exact obligations](TwentySampleFinalReduction.lean)

## Branch coverage

Write $d$ for the number of doubled patterns. The five fixed patterns and their
extra copies occupy $5+d$ physical rows. The remaining $15-d$ rows in the
sample have distinct codes. At least $15-3d$ of those codes meet each doubled
pattern in exactly one coordinate. To see this, each doubled pattern has at most
two excess incidences remaining after the fixed rows. Any extra row that fails
the single-intersection condition uses one of these incidences.
[Clean-row bound](TwentySampleMarkedClean.lean)

For a fixed marking, a certificate first excludes representative codes as possible
extra rows. Each transport includes a permutation of the fifteen coordinates and a
permutation of the five patterns, checked for preservation of the marking. Once
a whole orbit has been excluded for every sample, the next orbit can omit its
members from its pool. This remains valid when the next permutation rearranges
previously excluded codes. Lean checks coverage of each rooted pool and of the
last clean pool against the complete rank-four code domain.
[Orbit transport](TwentySampleOrbitBranch.lean) · [Terminal implication](TwentySampleOrbitCatalogue.lean)

For the three-double marking `[170,212,263,537,1121]`, there are six orbits of
viable clean codes. After five rooted exclusions, the clean lower bound forces
all six codes of the last orbit. In the presence of code 6273, the two codes
10369 and 12417 violate the triple condition. One checked rejection byte suffices
at this terminal. Regression examples change the target of a genuine coordinate
permutation, change its row permutation, corrupt this rejection byte, and remove
the exceptional child. The corresponding validations all fail in Lean.
[Physical controls](TwentySampleOrbitRegression.lean)

## Reproduction and evidence

The baseline input for cases 1–15 has 228 rooted branches, 177,265 tree nodes
and 32,091,541 rejection queries. The fifteen compressed archives occupy
17,852,212 bytes in total. Rehydration reproduced every source hash for 2,392
generated Lean files and all 228 inner archives. The independent conventional
enumeration and the formal checker use different branching algorithms.
[Certificate index](../checkpoint4/orbit-certificates/index.json) ·
[Untrusted emitter](../checkpoint4/emit_marked_clean_orbits.py) ·
[Lean assembly generator](../checkpoint4/assemble_sample_orbits.py)

The Lean kernel accepted all sixteen layout exclusions. Case zero uses the separate three-root and counting argument. The other fifteen use the archived orbit inputs above. Case four's five branch assemblies used 51 generated modules and 577,765 queries. The final join removes every sample at each of the three possible multiplicities and yields `CoverForty.no_fifteen`. Both numerical conclusions then follow from their proved equivalences. All 39 type and transitive axiom contracts passed. [Final theorem](Problem002.lean) · [Audit instructions](VERIFICATION.md)

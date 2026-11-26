# Twenty-point certificate route

## Color-tree checkpoint

The complete ordinary search exhausted all sixteen marked layouts in 214,432 nodes
and 114.55 CPU seconds including graph preparation. A second run reproduced every
per-layout count in 127.55 CPU seconds. The search checks the heredity of the charge,
column and triple restrictions on every selected prefix. Thirty-two small independent
enumerations, a planted compatible pair and two types of failure controls exercise
the counting and branching paths. [Search, controls and per-layout receipts](../checkpoint4/sample_color_search.md)

The Lean reduction from an arbitrary sample works with a list of actual physical
copies of the five fixed types and a set of singleton codes. The predicate on these
lists checks pair intersections, excess charges, column capacities, distinct triple
partners and the restrictions on both differing columns. On every prefix belonging
to a real sample it returns true. A certificate covers the eligible rows at a node
with independent color classes and exceptional rows. If there are too few classes,
the sample must use an exception. Checking the least such exception partitions all
possibilities and decreases the number of rows still needed. The hint format can
identify one concrete failed check per omitted row or pair. Lean checks that failure.
An alternate kernel replayed the complete mask-54 exclusion, including its cover-model
transfer, in 17.0 seconds (5,983 declarations).
[Physical-to-numeric reduction](TwentySampleNumericDomain.lean) · [Checker soundness](TwentySampleColorTree.lean) · [Certificate transfer](TwentySampleHintTransfer.lean)

In the first four-double marking eleven singleton extras remain. The four doubled axes
each have room for two more excess intersections, so at least three distinct extras
meet every doubled axis exactly once. The verified catalogue contains 46 possibilities,
with five representatives under block relabeling: 6273, 2092, 2352, 928 and 1920.
Lean excluded the first three representatives with complete per-branch certificates.
It also proves that any sample with 1920 yields one with 6273 or 2352.
The independent mask-54 branch is outside this list.
[Five-case equivalence](TwentySampleFiveRoots.lean) · [1920 reduction](TwentySample1920.lean)

**The entire first marking is now excluded in Lean.** After those three
representatives and 1920 are excluded, all three remaining clean types
928, 1416 and 1666 must occur. Eight further singleton rows remain.
The doubled types 263, 537 and 1121 have only six excess units between
them. At least two further rows must meet all three exactly once. Screening
rank-four sets against the actual fixed copies and the forced triad leaves
six such candidates, all in the excluded 6273 orbit. This closes the marking
without evaluating the 1,269-node certificate for 928. The unrestricted
sample reduction now has fifteen markings: three four-double, six
three-double and six two-double.
[Triad proof and six-mask catalogue](TwentySampleThreeClean.lean) · [Unrestricted fifteen-layout reduction](TwentySampleFirstMarking.lean)

The full-domain certificate for a second marking (case 4, with 263, 537 and
1121 doubled) has 16,860 nodes. Its compact archive can regenerate all 94
Lean modules. Independent Python replay accepted every inference. Kernel
checks of individual child modules exercise the transfer; the layout theorem
requires the complete assembly. See the checked theorem inventory for the
release status. [Compact input](../checkpoint4/color-certificates/layout-04.zip) ·
[Regeneration instructions](../checkpoint4/emit_layout_hint_chunks.md)

## From an arbitrary cover to a finite test

`TwentySample.unrestricted_sample` starts from a fifteen-block pair cover with capacities at most twelve. It pads, applies the sixteen-marked-layout theorem and selects exactly twenty actual rank-four points. Every copy of all five prescribed types is protected in that selection. This applies even when more than twenty rank-four points occur. The five fixed types supply five representatives and one additional copy for each of the two, three or four doubled types. Every other selected row is a singleton. [Physical selection](TwentySample.lean) · [Cover-to-sample theorem](TwentySampleModel.lean)

`singleton_sample` removes the fixed multiset. The remaining set has exactly 13, 12 or 11 distinct members, respectively. All meet every fixed and selected row. The self-inclusive intersection excess of each selected type is at most eight, each block has at most twelve low occupants, and the earlier triple-partner matching and light-column bounds apply to every subset. If two selected types have the same three-block intersection, the two differing blocks share no selected low point. Each differing block's low load plus twice the number of selected points containing the three common blocks is at most eight. Copies count individually. [Decomposition and hereditary bounds](TwentySamplePool.lean)

The theorem `no_fifteen_of_singleton_exclusions` in [TwentySampleCuts.lean](TwentySampleCuts.lean) identifies the outstanding finite implication. For each of the sixteen markings, prove that no set of the indicated size satisfies these whole-sample conditions. The implication is sufficient for the unrestricted lower bound. A realization of the necessary low conditions need not extend to a cover. The formal proof of that finite implication remains open.

## What has been eliminated

In the four-double case with masks 212, 263, 537, 1121 doubled and 170 a singleton, eighteen candidate rows cannot occur in the sample. For example, 106 and 170 share three blocks. Their two differing blocks include the column represented by bit 64. Four prescribed physical points from 212 and 1121 occupy that column, so adding 106 would raise its load to five. Its allowed low load is at most four. Fifteen such exclusions use load inequalities and three use a forbidden low point in both differing columns. The eighteen short witnesses compile in seconds. Direct kernel reduction over the general nested predicate was stopped after several minutes. The alternate kernel accepted the compact exclusion in 20.0 seconds including export, checking 3,206 declarations (12,040,044-byte export SHA-256 `2baa84c1587a9e17e4ad2046308638d0273599522ef6032f1865b81820faf0f2`). These eliminate individual rows within a marking.

Three more rows in the same marking are impossible. If row 338 occurs, the ten additional rows have a total remaining excess budget of five across types 212, 263, 537 and 338. At least five must hit each of these types exactly once. Eleven masks meet these clean-row requirements and the other fixed types; three are already forbidden. Three of the remaining eight can each occur once. Among the other five, distinct choices either miss each other or exceed the budget on 1121, so at most one occurs. This gives at most four clean rows. Two explicit permutations of the blocks preserve all colored rows and transport 588 and 1076 to 338. That brings the verified exclusions to 21 distinct candidate masks, leaving 196 in this marking. [Scarcity inequality](TwentySampleScarcity.lean) · [Counting contradiction](TwentySampleCube.lean) · [Relabeling and the orbit](TwentySampleOrbit.lean)

The initial alternate-kernel replay reached its recursion limit while reconstructing which of five fixed rows a multiset entry came from. Replacing that finite decision with direct multiset membership elimination removed the bottleneck. The final exported three-row theorem (27,275,037 bytes, SHA-256 `e1f4ccfc292bf8b2a1bba185eb23c370a3073329543eba6643655d1304532013`) and its dependencies passed Lean4Lean, with 6,204 declarations in 8.6 seconds including export. For an expensive auxiliary decision, inspecting the type of the named proof declaration can reveal an inexpensive general lemma.

In the second geometry (195,269,534,1066,2097), a low point meeting at least two of the spare blocks 12,13,14 must occur in both hub blocks 0 and 1. At most two distinct such types can occur. Two different ones force at least eight high points in the intersection of their differing spare blocks. If 195 is doubled, at least seven of these high points avoid both hubs and the third spare. Those of rank five have just four possible types. A separate restricted enumeration excludes nine off-hub singletons and finds an admissible eight-row control. Only the structural implications have passed Lean. [Structural proofs](TwoCoreBSpare.lean) · [Restricted enumeration and controls](../anchor/TwoCoreBOffHubProbe.py)

## Solver evidence

The four-double trial started with 217 candidate masks. A base SAT model gave an actual eleven-row sample satisfying its pair, incidence and budget constraints. It violates triple matching and includes forbidden row 106. Adding matching and light constraints exhausted a fifteen-second solver budget. The restricted experiment forcing 106 generated a 1.14 MB LRAT. The direct Lean witness above replaces that calculation. [Base and strong models, receipts and commands](../checkpoint4/two_core_sat.md)

A second encoding shares the fifteen column loads among all row constraints. For a twenty-point pairwise intersecting sample, the four column loads on a row sum to its self-inclusive excess plus twenty. The budget bound of eight is equivalent to a sum at most 28. This identity and its hypotheses were checked in Lean. With the matching and light rules, using shared loads cut the SAT instance from 214,268 clauses to 65,901 and 12,752 variables. Both shared-load searches reached fifteen seconds without a verdict. Fixing the known eleven-row control yielded SAT in the base model and UNSAT in the stronger one in under 0.04 seconds each. The encoding is experimental. [Load identity](TwentyColumnLoads.lean) · [Shared-load encoder](../checkpoint4/two_core_shared_loads.py)

A different experiment considered graph adjacency between candidates that can be added in pairs to the fixed rows. All sixteen graphs contain cliques of the required size, and each saved clique fails a collective sample condition. The one-row filters leave 199 to 249 possible rows across the markings. Graph-only clique numbers cannot discharge the finite implication. Recheck the saved witnesses with `python -B checkpoint4/check_sample_pair_controls.py` from the Problem 002 directory. [Controls](../checkpoint4/sample-pair-controls.json) · [Independent evaluation](../checkpoint4/check_sample_pair_controls.py)

The next certificate should track collective capacities while branching, and retain compact witnesses for every discarded candidate or class. A generic resolution proof for a row that a ten-point incidence count already excludes offers poor verification cost. The v1.11 review inventory independently specifies both the twenty-point reduction and the 21 exclusions. The ordinary finite tests and remaining cases are visible in the complete source archive. The publication gate continues to fail on the unrestricted lower bound and the two claims that depend on it.

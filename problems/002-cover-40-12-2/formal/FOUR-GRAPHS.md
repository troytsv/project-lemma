# Four fixed residual covering problems

For each row in the table, decide whether eleven subsets of size at most twelve can cover every required pair on 38 labeled vertices. The twelve-block controls show that the threshold is within one block in every row. Excluding eleven in all four rows is equivalent to the missing forty-point impossibility theorem.

| Nonsingleton signatures | Singleton group sizes in coordinate order | Required unordered pairs | Edges lost on deleting one row of our twelve-block control |
|---|---|---:|---:|
| 7 | 9, 9, 9, 10 | 523 | 22–52 |
| 3, 3 | 8, 8, 10, 10 | 524 | 24–52 |
| 3, 5 | 8, 9, 9, 10 | 523 | 26–50 |
| 3, 12 | 9, 9, 9, 9 | 523 | 25–50 |

## From an arbitrary cover to the four graphs

The doubled-witness theorem supplies two distinct points with the same four-block membership pattern in a full witness. Remove them and their four blocks. Each remaining point has a nonempty signature on these four blocks, and each of the four coordinates occurs ten times. Two residual points require a common outside block precisely when their signatures are disjoint. Conversely, append the two distinguished points to each anchor, restore the anchor incidences specified by the signatures, and keep the residual blocks. All pairs are covered. The lifting proof works for any number of residual blocks. The forward proof allows both point and block relabeling and uses the established padding theorem for blocks smaller than twelve. Thus it suffices that *some* full witness realizes a graph.

The four margins sum to forty on 38 nonempty signatures. A signature of size three costs two surplus incidences. Alternatively there are two signatures of size two. There are four choices of triple and 21 unordered pairs with replacement from six two-subsets. The pair signatures can coincide, share a coordinate, or be disjoint. Lean verifies the 25 labeled representatives, their coordinate permutations, and their four margins. A coordinate constraint determines each singleton multiplicity once the exceptional signatures are fixed. Fiberwise permutations of the 38 vertices realize equal histograms. The implementation numbers exceptional vertices first and the singleton groups afterwards. The independent specification uses interval endpoints and integer bitwise intersection. [Lifting](DoubledAnchor.lean) · [Finite data](AnchorLayoutData.lean) · [Histogram and transport proof](AnchorLayouts.lean) · [Independent graph specification](PublicationSpec.lean) · [Statement alignment](AnchorAlignment.lean)

## An analytical obstruction inside three graphs

Consider any complete cut with sides of ten and 28 points in eleven blocks of capacity twelve. Each member of the ten-point side occurs at least three times. Let there be (m) members of replication three and (h=10-m) members of higher replication. In a block write (l,u,o) for the two populations from this side and the number of outside points. Then Σl = 3m, Σu ≥ 4h, and Σlo ≥ 28m. The last inequality counts every required outside meeting of every low member.

Suppose h ≤ 3. On each block, 15l + 5u ≤ 3l(l+u) + 18. Check l = 0 through 4 separately, and use l ≥ 5 thereafter. The capacity l+u+o ≤ 12 gives 15l + 5u + 3lo ≤ 36l + 18. Summing yields 21m + 20h ≤ 198. Substituting m+h=10 gives 210−h ≤ 198, contradicting h ≤ 3. Thus at least four members have replication at least four. In a saturated singleton group, all 28 outside signatures omit its coordinate, so this cut argument applies directly.

A block containing at least seven members of the ten-point side meets at most five outside points. Two further blocks through any of those members each meet at most eleven outside points. Since 5+11+11 < 28, every such member has replication at least four. In the first graph, if the triple-signature point has at most one residual block, this block contains the entire opposite singleton group of ten. All ten then have replication at least four. The disjoint-pair graph has no saturated group of ten. None of the four complete graphs has been excluded. [Cut and row proofs](AnchorGroup.lean) · [Triple-signature application](AnchorAlignment.lean)

## Positive and negative controls

The equal-pair witness comes from the historical doubled sixteen-block construction. To obtain the three other witnesses, remove a rank-four twin pair, modify the exceptional signatures and rebalance singleton sizes. Exchange points within residual rows until every required edge is covered. Search supplied the arrays only. Lean checks all row sizes and every required pair. Lifting with b residual blocks gives 4+b ordinary blocks, so the Problem 001 lower bound gives b ≥ 11. These two arguments prove that each of the four residual minima is either eleven or twelve. An independent checker reconstructs the edge sets from the four exceptional multisets. It also checks all 48 ways to delete one row of a supplied witness. Those failed deletions are restricted controls. [Twelve-block witnesses](AnchorWitness.lean) · [Independent replay](check_anchor_witnesses.py)

## Verification and remaining obligation

Run the clean build in [VERIFICATION.md](VERIFICATION.md). From the problem root also run `python -B formal/check_anchor_witnesses.py`. This calculation covers the four fixed graphs. The unrestricted theorem is in [Problem002.lean](Problem002.lean). The independent conventional replay passed its ten commands in 471.3 seconds in this checkpoint.

After compilation, the following commands reproduce the independent kernel checks in a shell with the compiled modules on LEAN_PATH.

```sh
leanexport AnchorAlignment -- CoverForty.DoubledAnchor.four_fixed_graphs CoverForty.DoubledAnchor.ten_group_high CoverForty.DoubledAnchor.triple_single_row > graphs.ndjson
lean4lean --import graphs.ndjson
leanexport AnchorWitness -- CoverForty.DoubledAnchor.fixed_bounds > bounds.ndjson
lean4lean --import bounds.ndjson
```

The local graph and cut export comprised 57,680,785 bytes. Lean4Lean checked 10,989 declarations in 13.4 seconds. The separate witness and lower-bound export passed Lean4Lean on 17,128 declarations in 16.7 seconds. Export hashes depend on the module paths used when compiling private declarations. Exact reproduction uses the release source hashes, theorem types and independent kernel verdicts.

Earlier eight-second SAT pilots on each eleven-block graph produced no verdict. At this checkpoint, three overlapping diagnostic elaborations and one subsequent large elaboration were stopped; their sampled process CPU totals exceeded sixteen minutes before stopping. The finished reduction uses indexed arrays, smaller declarations and explicit linear arithmetic. CPU totals for all reasoning and proof iterations were not metered. The next missing certificates concern arbitrary eleven-block assignments. Extending SAT work requires a verified correspondence between the actual numeric clause generator and these four graphs, plus a checked refutation for each. The twelve-block controls give a positive test for every encoding. An alternative is to strengthen the structural bounds for the remaining multiplicities. Timeouts and the four upper witnesses leave the lower-bound question unchanged.

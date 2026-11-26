# Rank-five multiplicities at twenty low points

## What Lean proves

In a hypothetical full fifteen-block cover, suppose precisely one rank-four membership pattern occurs twice. Exactly twenty points then have rank four, and exactly twenty have rank five. At least one rank-five pattern occurs three or more times. The one-double hypothesis counts distinct patterns. Point labels, block labels, the identities of the repeated points and the rank-five patterns are arbitrary. The earlier doubled-witness equivalence permits full covers when testing the original capacity-at-most-twelve problem.

1. Let n be the number of rank-four points. For distinct low points let e equal their common block count minus one. Write Q for the ordered sum of e(e−1), and R for the number of ordered twin pairs in a chosen set of high points. A rank-five twin means a distinct point with the identical incidence row.
2. Removing one copy of the doubled low leaves distinct low rows. Triple-overlap partners of any one pivot in this set have the same row. Inserting the copy back gives Q ≤ 2n+14, with Q divisible by four. The joint frame lower bound gives Q > 2n+14 for n ≥ 22. Thus n is twenty or twenty-one. At twenty-one, any selection of eighteen high rows has R ≥ 50.
3. A high point spends four of its sixteen units of excess on each other copy of its row. Thus the selection has R ≤ 72. If the low twin lacked a triple-overlap partner, Q ≤ 52, incompatible with the frame at this upper bound on R. The triple partner forces ten points into two common blocks. Each of the ten has rank at least five. A rank-five member pays at least nine excess units on the group and three additional units on each twin, allowing at most two other copies.
4. Outside those ten points and the twenty-one lows there are only nine points. Every high fiber of size at least four in the selection lies there. At most five of those nine points can belong to size-five fibers. Counting an allowance of two twins per selected point, plus one for each member of a size-four-or-larger fiber and one more for each member of a size-five fiber, gives R ≤ 36+9+5 = 50. Equality forces every selected point to have a twin. No low row can lie inside a repeated high row, since two copies would each use three of its five units. The frame with high weight one quarter gives a contradiction at n=21, R=50, Q≤56.
5. At n=20 the one-fifth frame gives R ≥ 20. If every high fiber had size at most two, all twenty high points would have a twin and R would equal twenty. The one-quarter frame again gives a contradiction, now at Q≤52. [Proof of the combined result](RankFive.lean) · [Frame bounds](IncidenceBounds.lean) · [Ten-point group](PackedGroup.lean) · [Finite-fiber count](FiberCount.lean)

## A second route through the twenty-point case

The sharper arithmetic claim concerns any full cover with n=20 and Q≤52. Its hypothesis allows arbitrary multiplicities of the low types. Compress the high points into classes of sizes one through five. A class of size five exhausts its entire surplus on its own members. Every other row therefore meets it once. Project away all such classes and give the remaining high classes rational weights. For each partition, the exact checker bounds the squared inner products over all admissible excesses by a small knapsack recurrence. All 192 partitions admit strict contradictions in the numerical model. The smallest margin is 1707/812500. The weights use no allowance specific to one doubled low type. [Derivation, certificates and replay](weights/README.md)

The independent integer program `screen_five_partitions.py` uses a different one-quarter frame and bounds based on the triple-partner graph. It screens 192 partitions at each Q in {44,48,52}. The surviving profiles have four rank-five representatives meeting each other and every low exactly once. The direct four-anchor lemma excludes these profiles under those assumptions. This screening program is an exploratory cross-check. Its row tags and pruning rules have no end-to-end Lean completeness proof. [Four-anchor proof](FourHighFrame.lean)

## Verification and priority

The independent statement `PublicationSpec.oneDoubleHighTriple` checks the principal structural result of the first section. Export its entire dependency closure with the current compiled module directory first on LEAN_PATH.

```sh
leanexport RankFive -- CoverForty.Incidence.one_double_high_triple > rank-five.ndjson
lean4lean --import rank-five.ndjson
python -B weights/verify.py
python -B screen_five_partitions.py
```

Lean 4.36 compiled the 40 modules present at the first build for this checkpoint in 448.8 seconds including the publication gate. The new contract passed. The three missing principal contracts kept the gate closed. lean4lean independently checked 10,724 declarations in 10.9 seconds including export; the proof export had 55,776,409 bytes and SHA-256 `4e87f60caa20f1081b3b9ba73c9dafd594ea239e564fd68af27016b7f345fa24`. An earlier export used a stale incidence module and failed independent checking. Reordering the search path to match the successful build fixed that export. Separate measured runs took 1.000 CPU second for the rational verifier and 10.078 CPU seconds for the exploratory partition screen. These figures do not measure model reasoning or total development CPU time.

The literature comparison on 26 November 2026 covered excess multigraphs in fixed-block coverings, intersection matrices, duplicate incidence rows in equivalent fractional formulations, finite frame potentials and exact data for the forty-point target. Horsley's covering inequalities and the earlier thirteen-block methods are relevant precedents. The parameter-specific rank-five restriction and projected weight certificates were not located in those sources. Historical priority remains uncertain. The live La Jolla entry returned HTTP 502, and the successor history and Palomar endpoints could not be read on this check. The prior registry and historical-source audit remains the basis for those comparisons. [Horsley](https://arxiv.org/abs/1409.0485) · [Thirteen-block precedent](https://utilitasmathematica.com/index.php/Index/article/view/419) · [Weighted dual covering formulation](https://link.springer.com/article/10.1007/s10623-024-01418-6) · [Earlier source audit and access gaps](../checkpoint3/NOVELTY.md)

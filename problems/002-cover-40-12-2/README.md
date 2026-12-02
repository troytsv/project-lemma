# Problem 002 · Pair Coverings at Ratio 3/10: The Exact Value of C(40, 12, 2)

**Public research preprint v2.0.0, 1 December 2026.** Lean 4.36.0 verifies that fifteen indexed blocks of capacity twelve cannot cover all pairs on forty points. All 42 theorem contracts passed a hosted replay of the exact tagged source, including the exact value sixteen, the full ratio family, and the scaled bipartite theorem. The independent conventional replay passed all ten commands. [Release assets](https://github.com/troytsv/project-lemma/releases/tag/cover-40-12-2-v2.0.0) · [Manuscript](paper/paper.pdf) · [Unconditional Lean proof](formal/Problem002.lean) · [Reproduction](formal/VERIFICATION.md) · [Historical priority review](solution/PRIORITY.md)

## Earlier local checkpoints

**Local review v1.12.0.** Lean excludes one entire four-double marking. Three color-tree certificates and a counting argument leave fifteen possible marked layouts. The ordinary exhaustive search rejected all fifteen as well. The three principal publication contracts still require kernel-checked exclusions sufficient to cover every remaining case. [Proof and remaining cases](formal/TWENTY-SAMPLE.md) · [Manuscript](paper/paper.pdf)

**Historical local review v1.11.0.** Every hypothetical fifteen-block cover yields a sample of twenty rank-four points with one of sixteen markings in two geometries. Lean checks that 21 of the 217 candidate singleton rows in the first four-double marking cannot occur. The remaining whole-marking exclusions continue to block the exact covering-number claim. [Sample theorem and verification](formal/TWENTY-SAMPLE.md) · [Review manuscript](paper/paper.pdf)

**Historical review v1.7.0.** The complete five-type exclusion and marked normalization reduced the problem to 22 layouts. [Earlier proof, certificate timings and cases](formal/FOUR-BOUND.md)

**Six-type checkpoint.** All four six-type configurations were excluded in Lean. [Six-type proof](formal/SIX-BOUND.md)

**Local review v1.6.0.** A full hypothetical fifteen-block cover has two through six doubled rank-four types. At exactly five, Lean reduces all coverings to two explicit geometries. The conventional exclusion at scale four still awaits complete Lean verification. [Exact-five proof and reproduction](formal/FIVE-PACKING.md) · [Seven-type exclusion](formal/SEVEN-BOUND.md) · [Review manuscript](paper/paper.pdf)

**Historical local review v1.5.0.** Lean proves that a hypothetical full fifteen-block covering has two through seven doubled rank-four types. Unrestricted fifteen-block feasibility is equivalent to eight fixed residual problems on 33 points. The conventional argument gives sixteen, and the end-to-end Lean proof at scale four remains open. [Proof map and remaining obligations](formal/MARKED-FIVE.md)

Lean also verifies all other positive family scales, the exact scaled bipartite theorem and the equivalence between fifteen-block feasibility and four residual graphs on 38 points. [Four-graph proof and replay](formal/FOUR-GRAPHS.md) · [Proof dependencies](formal/DEPENDENCIES.md)

The dated checkpoints below preserve what had been established at the time of each investigation.

**Fourth checkpoint, 25 November 2026.** A fifteen-block cover has at most one doubled rank-four pattern and between twenty and twenty-three rank-four points. With twenty-three, exactly one pattern is doubled. Two exhaustive searches excluded the two-, three- and four-doubled-pattern cases. All remaining cases obey the sixteen-type pivot restriction. The value remains 15 or 16. [Proofs, replay and historical review](checkpoint4/README.md)

**Third checkpoint, 25 November 2026.** At most four membership patterns can be doubled and at most twenty-six points can have rank four. Two independent finite searches exclude the five- and six-pattern cases. [Proof and replay](checkpoint3/README.md) · [Claim-level literature and priority review](checkpoint3/NOVELTY.md)

**Second research checkpoint, 25 November 2026.** Any fifteen-block cover has at most six doubled four-block patterns and between twenty and twenty-seven rank-four points. Both ten-pattern classes and every nine-, eight- and seven-pattern class have been excluded. At twenty-seven rank-four points only five or six doubled patterns remain possible. The interval remains 15–16. [Proofs, tables and independent replay](checkpoint2/README.md)

**First research checkpoint, 25 November 2026.** Let C(v,k,2) be the smallest number of k-element subsets of a v-element set covering every unordered pair. The verified interval is **15 ≤ C(40,12,2) ≤ 16**. The lower bound follows from Project 001. An independent check of the known sixteen-block construction covers all 780 pairs. The search produced no fifteen-block witness or unrestricted impossibility proof.

## Results that apply to any candidate solution

- At least twenty points belong to exactly four blocks. A four-block membership pattern occurs at most twice. **Any two distinct patterns occurring twice intersect in exactly one block, and at most ten such doubled patterns exist.** The proof uses an auxiliary exact result: covering all 320 cross pairs of a 16-set and a 20-set by blocks of size at most twelve requires exactly ten blocks. Lean checks the lower and upper bounds of this auxiliary problem. [Proof and reduction](RANK-FOUR.md) · [Lean theorem](formal/Bipartite.lean)
- Any pivot of rank four leaves 39 partners and 44 incidences in its four blocks. At least 34 partners are exclusive to one pivot block, with at least six in each group. The 561 labeled layouts become **41** up to relabeling the four blocks. Groups of size 10 or 11 contain at most six rank-four points. [Derivation, orbit data and checker](anchor/README.md)
- An automorphism cycling the blocks in **three five-cycles** is impossible, by a weighted count. Splitting coordinates of the thirteen-point projective plane into fifteen also fails. More generally, after deleting any two block coordinates, the membership types of the points outside those blocks cannot all be lines of that plane on the remaining coordinates. The latter exclusion has an independently replayed integer certificate. [Proofs and scope](OBSTRUCTIONS.md) · [Certificate verifier](search/verify_plane.py)

The geometric exterior theorem allows arbitrary memberships for all points in either of the two deleted blocks. The bound on doubled rank-four types applies even when neither symmetry nor projective geometry appears. The numerically explored two-triple anchor cases and earlier doubled-pair restrictions are preserved in the [anchor notes](anchor/README.md). The cross-pair theorem now excludes the entire two-doubled-types-with-two-common-blocks branch.

## Ratio family and priority

| Positive n | C(10n,3n,2) |
|---|---:|
| 1 | 17 |
| 2 | 16 |
| 3 | 15 |
| 4 | 16 (unconditional Lean proof) |
| Every n ≥ 5 | 15 |

The standalone verifier checks seven finite constructions, then the common-support addition argument covers every larger scale. The exact values for n=2 and n=3 already appear in primary literature. The n=2 lower bound relies on that published result. The project has not established priority for the family or the auxiliary structural results. The older Todorov proceedings and complete Mills paper remain source gaps. [Independent audit](family/README.md) · [Gordon, Kuperberg and Patashnik, Table 2](https://arxiv.org/html/math/9502238)

## Construction experiments and resources

| Experiment | Outcome |
|---|---|
| Complementary-transversal branching from 28 historical constructions | 112 capped runs, 6,720 relaxation nodes. No witness. Hitting-set relaxations sometimes become feasible before mutual intersection is imposed. |
| New point types from minimal transversals | 2,790 restricted pools returned infeasible. These pools allow types outside the original 20-type support. |
| Rebuild three to six entire blocks of a near-cover | 168 exact completion attempts from six seeds. 41 returned infeasible and 127 timed out. |
| Fix only the exterior type support and allow two completely free interior blocks | 371 perturbed exterior supports. The solver exhausted 249 and left 122 unfinished. No witness. |
| Complete projective exterior | 11 cases represent all 2,380 admissible projective line subsets. The independent checker verifies every price inequality with integers and rejects a corrupted certificate. |
| Doubled pairs | A restricted affine-plane construction attempt failed. A linear program suggested a cross-pair obstruction. Eliminating the solver gave the elementary exact proof in Lean. |

The main four construction searches consumed **393.70 process CPU seconds** together. Smaller probes, certificate generation, independent replays and the final Lean check bring the recorded computational work to approximately **7½ minutes**. Search timers exclude interpreter startup, installation and earlier Lean editing iterations. The original one-hour allowance was aggregate. All search workers used one solver thread; proof and family audits used short independent local checks. No rented compute or paid API was used. [Timing receipts and replay notes](search/README.md)

## Historical research checkpoint

At this checkpoint the outstanding cases had two through six doubled types. The subsequent kernel-checked proof covers every admissible family through the sixteen marked twenty-point sample layouts. [Final proof](formal/Problem002.lean)

## Replay and provenance

From this directory, run `py -3 -B verify_checkpoint.py` for the standard-library family, anchor, corruption-control and certificate checks. Run `./formal/replay.ps1` on the project machine for Lean 4.36.0, using the pinned dependencies and compiled Solution module of Problem 001. This checks the new proofs and prints their axioms; it reuses the existing Problem 001 build. [Lean receipt](formal/replay.txt) · [Problem 001](../001-mills-number-14/README.md)

Troy Valiyaparampil (Independent researcher) is the manuscript author. He selected the target and directed the investigation. Codex developed the arguments and computational search, with GPT-6.2 Sol assisting the independent family and anchor audits. The research record is local. No external submission or registration was made.

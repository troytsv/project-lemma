# Seven doubled types

The frozen v1.6.0 primary Lean build passed. Alternate replay of its
unchunked root equality hit Lean4Lean's deterministic reduction limit,
and NanoDa reached its separate 900-second limit on the same export.
The current generator partitions the initial low-row filter by smallest
coordinate and computes transverse masks by successive core rows.
The case-one root equality alone then passed Lean4Lean in 4.7 seconds
(738 declarations). The primary kernel also rebuilt each of the three
new root modules, their exclusion proofs and the global seven-type
exclusion. The [generator](../checkpoint2/extension/graded_root_proof.py)
contains the finite partitions checked by Lean.

Lean proves that a fifteen-block covering on forty points with block capacities at most twelve has at most six distinct doubled rank-four point types. The earlier lower bound of two applies after padding to full blocks; padding can change the number of doubled types.

The proof first normalizes all seven doubled types using actual point embeddings and a single block permutation. Relabeling preserves their exact count. The seven-line catalogue has five representatives. The first, third and fourth use a graded search that branches on whether a particular residual rank-four type occurs. Each remaining low type occurs at most once; higher-rank points meet every protected row and jointly have at most twenty incidences above rank four. A price leaf verifies the lower charge on high rows and accounts for each underpriced low row once. A cardinality leaf counts how many possible low rows remain. The second representative has one underpriced row and fails a direct aggregate inequality. A single price excludes the fifth representative, even if the covering has additional doubled types.

| Representative | Checked evidence |
|---|---|
| 1 | [69-node graded proof](GradedSevenOne.lean) |
| 2 | [Exceptional-row charge](GradedSeven.lean) |
| 3 | [251-node graded proof](GradedSevenThree.lean) |
| 4 | [315-node graded proof](GradedSevenFour.lean) |
| 5 | [Single price](GradedSeven.lean) |

[Exact-count relabeling](ExactCountNormalize.lean) · [Physical-to-numeric correspondence](GradedNumeric.lean) · [All five cases joined](SevenBound.lean)

The concrete checks for representatives 1, 3 and 4 took 119.0, 390.2 and 414.3 wall seconds in separate runs. Each intermediate state is stored explicitly. Lean verifies its transition from the parent before using it. Integer prices and comparisons run in the kernel. The three files regenerate from the historical graded certificate with `python checkpoint2/extension/lean_graded_seven.py 1 3 4` from the Problem 002 directory. The independent conventional replay and provisional v1.5.0 archive document the earlier upper bound of seven. This proof narrowed the outstanding counts to two through six. The [final audit](FINAL-AUDIT.md) records all three principal theorems.

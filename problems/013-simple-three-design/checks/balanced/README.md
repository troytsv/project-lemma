# Independent balanced-derived checks

Run `python3 -B checks/balanced/verify.py` from the Problem 013 directory.
The run uses Python's standard library and reads the certificate next to its verifier.

The path enumeration starts with two disjoint six-sets on 15 points.
Each next block takes the three points outside the last two blocks and three
points from the penultimate block. Within each cell of the earlier membership
partition, the checker uses the lowest labels. This preserves a representative
of every continuation up to relabelling. It tests all allowed intersections
and the restriction that three distinct blocks share at most two points.

The unique seven-block path from that enumeration is matched to the stored
price certificate. The verifier checks all 5,005 physical six-sets and finds
863 eligible exterior blocks. Each scores at most −13. The residual mass of
28 has score at most −364, while its subset incidences require at least −361.
The positive control uses 188 rational exterior weights for the six-block
prefix. The replay also checks a reversed and relabelled seven-block path
and confirms that reversing all prices loses the separation.

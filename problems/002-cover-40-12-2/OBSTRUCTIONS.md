# Structural obstructions at forty points

Use fifteen block coordinates. Each of the forty points has a nonempty membership set, and every two must intersect. Coordinate loads are at most twelve. Blocks can be padded to size twelve without losing coverage. With exact block size, the sum of all point ranks is 180. No three blocks through a point reach more than 33 other points, so the minimum rank is four and at least twenty points have rank four.

For a positive type T of size d and multiplicity m, sum the loads on T. Each point contributes at least one unit and each copy of T contributes d. Hence **40+(d−1)m ≤ 12d**. In particular a rank-four type occurs at most twice, so at least ten distinct rank-four types are required. The [Lean module](formal/Checkpoint.lean) proves the inequality for arbitrary integer-weighted intersecting supports of mass forty. The [stronger repeated-type theorem](RANK-FOUR.md) shows that the doubled four-types form a linear family of at most ten members.

## A block permutation of cycle type (5,5,5) is impossible

Assume the multiset of point types is invariant under this permutation. Label the three cycles A, B, C. A rank-four point is not fixed as a type, since an invariant subset is a union of five-cycles. Its orbit has five distinct types. Each two must meet. The distribution of four memberships over the three cycles has the following possibilities up to relabeling.

- **(4,0,0).** The five types are all four-subsets of the first cycle. Every point needs at least two memberships there in order to meet all five. That would require at least 80 memberships in 60 slots.
- **(2,1,1).** The doubleton gives only two possible nonzero differences modulo five. The singleton entries have no nonzero differences. At least one translate of the type misses the original.
- **(2,2,0).** Each of the ten occupied coordinates occurs in exactly two orbit types. To hit all five, every point needs at least three memberships in those ten coordinates. The available 120 slots are thereby exhausted, although the original type uses four.
- **(3,1,0).** This is the only remaining possibility. Fix such an orbit and name its triple cycle A and its singleton cycle B. For any point let a,b,c count its memberships in A,B,C. Hitting the five translates requires 3a+b≥5, by summing its five intersections.

Give the point charge 3a+2b+c. If its rank is at least five, write the charge as rank + 2a+b. For a=0, a=1 or a≥2, the hitting inequality implies 2a+b≥4. Every higher-rank point therefore has charge at least nine. Every rank-four point belongs to an orbit of profile (3,1,0) in some order. The hitting inequality allows only (3,1,0), (3,0,1) or (1,3,0) relative to the named cycles. Their charges are eleven, ten and nine. Summing over the forty points gives strictly more than 360, since the chosen orbit has charge eleven. The three cycles have at most sixty memberships each, giving a total of at most 3·60+2·60+60=360. This proves the exclusion, including covers with fixed individual points of higher rank. Order-five actions with fixed **blocks** are outside the conclusion.

The charge also constrains nonsymmetric designs containing the five translates of a (3,1,0) type. Every point still hits the translates. A point with charge below nine must have rank four, has charge exactly eight, and has profile (1,2,1) or (2,0,2). Each of the five specified points contributes two units above nine, for ten units in all. Thus at least ten other points must have one of the two low-charge profiles. This condition can be used without assuming the entire configuration shares the symmetry.

## Splitting coordinates of the projective plane

Consider the 13 points and 13 lines of PG(2,3) as block coordinates and allowable projected point types. Map fifteen block coordinates onto thirteen. Assume the image of each of the forty membership sets is exactly a line. This allows arbitrary nonempty selections within each occupied fiber and arbitrary multiplicities for projected lines. A line avoiding split coordinates has multiplicity at most two by the rank-four bound.

**One coordinate with three copies.** Nine lines avoid it, so the number S of points on the four lines through it is at least 22. If each uses at least two of its copies, 2S≤36. Otherwise choose a point using one copy on line E of multiplicity e. Every point on a different line through the split must use that copy, since two plane lines have a unique intersection. Hence S−e≤12. On the three other coordinates of E, the e points on E contribute 3e and the 40−S off the pencil each contribute one. Thus 3e+40−S≤36. Together the inequalities give S≤16, a contradiction.

**Two coordinates with two copies each.** Six lines avoid both. If the two pencil totals are A and B, and w is the multiplicity of their common line, then A+B−w≥28. In one pencil of total S, a clone shared by every point gives S≤12. Otherwise both possible singleton choices occur. They must occur on the same exceptional line E, since points on distinct lines through this split cannot meet at another coordinate. All points on the other lines use both copies. Hence 2S≤24+e. If E is the common line, e=w. Otherwise its three unsplit coordinates give 3e+40−S≤36 and therefore 5S≤68, or S≤13. Applying the resulting bound to both pencils yields A+B−w≤max(26−w,24)≤26. This contradicts 28.

Both exclusions are sharp for the *maximum population* at capacity twelve: take three copies of each of the thirteen projective lines and choose one representative per original coordinate. This gives 39 points. Unused coordinates are allowed in the capacity formulation. The Lean file checks the numeric eliminations. The incidence reasoning above supplies their geometric hypotheses.

## Two arbitrary rescue blocks and a projective exterior

**Theorem.** In any putative fifteen-block cover, delete any two block coordinates U,V and consider the points belonging to neither. Their full membership sets cannot all be lines of a common copy of PG(2,3) on the remaining thirteen coordinates. There is no assumption on the other points or on how U and V meet.

At least 16 points lie outside U∪V. Each exterior line has multiplicity at most two. Consequently at least eight distinct lines occur. The [integer certificate](search/plane-certificate.json) covers all 2,380 subsets of eight or more lines in the fixed labeled plane. Eleven representatives suffice. The independent verifier checks that each proposed permutation is an automorphism of the incidence structure and that the union of the generated orbits is the full required set. Relabeling covers arbitrary copies of PG(2,3).

For a fixed exterior support W, its multiplicities are one or two. Interior points belong to U only, V only, or both. Each interior point must meet every member of W on the thirteen ordinary coordinates. Moreover, every U-only point must meet every V-only point there. To obtain an upper bound, shrink each ordinary part to a minimal hitting set of the constraints on its own class and temporarily drop the cross-class intersection requirement. Shrinking can only decrease loads and it preserves the number of points. Multiple points can shrink to the same type. Each resulting interior type still has multiplicity at most twelve because it lies in U or V.

At a separation node with cut S, either every V-only ordinary part meets S, or some V-only part lies in its complement. In the latter case every U-only ordinary part meets the complement. The two child relaxations therefore cover all genuine configurations at the parent. The cut can be chosen by a heuristic without affecting the logic. Both-class points only need to hit W. At a packing leaf with lower and upper type multiplicities l and u, subtract the lower multiplicities from each of the fifteen capacities to obtain residual capacities r. For nonnegative integer coordinate prices p and positive denominator d, the total possible population N obeys

$$
dN \le d\sum_j l_j + \sum_i p_i r_i +
\sum_j (u_j-l_j)\max\left(0,d-\sum_{i\in T_j}p_i\right).
$$

This follows by charging each added copy to its coordinates and bounding the unpaid part of its unit objective by its remaining multiplicity limit. Every terminal certificate makes the right side strictly smaller than 40d. One integer split on a type multiplicity is needed. Its two branches partition the entire integer interval.

The [independent checker](search/verify_plane.py) imports no solver and uses integer arithmetic. It computes minimal hitting sets anew by examining every nonempty thirteen-bit mask and testing whether every bit is necessary. It checks 100 separation nodes, 111 packing leaves, one integer split and 112 terminal price inequalities. The floating-point linear solver only suggested the prices; the independent integer checks establish the inequalities. This excludes both elementary split constructions above and allows substantially more freedom in the two rescue blocks. The theorem supplies a necessary condition on all choices of two blocks. It does not classify the possible nonprojective exteriors.

See also the independent [four-block anchor enumeration](anchor/README.md), which has no projective or symmetry assumption.

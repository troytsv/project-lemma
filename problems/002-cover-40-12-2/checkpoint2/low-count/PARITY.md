# Odd dependencies among rank-four membership vectors

This applies to singleton types as well as doubled ones. Suppose an odd number k of distinct rank-four types in a fifteen-block cover have binary sum zero. Equivalently, each block occurs in an even number of these types. Let h count the actual points of those types, including repeated copies.

For a point with membership mask R, sum |R ∩ T| over the selected types T. This is even by the coordinate parity condition. Every summand is at least one; this includes a point of a selected type since it has four memberships. Subtract k. The resulting excess is odd, so it is at least one. At any of the h selected-type points, its own summand contributes three excess units. Across the forty points we need at least 40+2h units. Each selected type has only 48 incidences across its four blocks and hence at most eight units across all forty points. Thus

    40 + 2h ≤ 8k.

In particular three or five distinct rank-four patterns with binary sum zero cannot occur, even once each. Seven distinct patterns with binary sum zero can contain at most one doubled type, since then h ≤ 8. These exclusions require no linearity assumption on the selected types. The five-line catalogue's second representative has binary sum zero. Thus even its five-singleton version is impossible. The exact solver independently excludes its doubled version.

For an odd family with nonempty XOR support W, at most 12|W| points meet W. Each point outside that set has odd excess. All h points matching a selected type have at least three units of excess. This gives the weaker bound 40−12|W|+2h ≤ 8k. It is valid without requiring those h points to miss W.

A continuation can use the zero-sum exclusion on the *entire* population of four-types. It applies when there are no doubled patterns. It does not by itself force a zero-sum five-subset to exist.

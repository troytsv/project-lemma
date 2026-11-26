# At most twenty-seven points have rank four

Let n count actual rank-four points and d count the distinct doubled types. The first checkpoint gives n ≥ 20. The core classification gives d ≤ 6. The [centered Gram inequality](GRAM-BOUND.md) then gives n ≤ 29. The following additional restrictions cut this to **n ≤ 27** and constrain d even when the repeated-pattern search is inconclusive.

## Triple intersections force blocks with few rank-four points

Join distinct rank-four types when they share three coordinates. The [two-triple anchor theorem](../../anchor/README.md#two-rank-four-points-with-triple-signatures) makes this graph a matching. Indeed, any point with two rank-four partners of triple intersection must see the same membership type on both partners. Distinct doubled types intersect once. Write x for the number of matched doubled–singleton type pairs and y for the number of matched singleton–singleton pairs. There are m = 2x+y actual unordered point pairs with triple intersection. Also x ≤ d and x+2y ≤ n−2d.

Consider two matched types S∪{a} and S∪{b}, where |S|=3. Relative to a pivot of the first type, the other point uses two of its five excess incidences and misses a. At most three other partners with shared signatures can contain a. At least eight of the eleven partners on a therefore have singleton signature {a}; all must also occur in b to meet the other point. This proves |block(a) ∩ block(b)| ≥ 8. Every point common to two blocks with intersection at least seven has rank at least five: these blocks cover at most seventeen points, and two further blocks through the point add at most twenty-two. Thus each of a and b contains at most four rank-four points.

For a matched doubled–singleton pair, use the singleton as pivot. Both copies of its partner have the same triple signature, spending four of the five units, so the singleton group on its unshared coordinate has at least ten points. All ten use the unshared coordinate of the doubled type, which must also contain its two copies. Thus both unshared blocks have at most two rank-four points. The doubled side's unshared block has exactly the two copies as its rank-four occupants. These x doubled-side blocks are distinct, and none can be the singleton-side block of another such match, since the latter contains its singleton. The x singletons require at least ceil(x/2) further blocks.

Let t count blocks with at most two rank-four points, and f count additional blocks with three or four. Every point in every matched type uses its unshared block once. This accounts for 3x+2y distinct point incidences on those blocks, so

    t ≥ x+ceil(x/2),     2t+4f ≥ 3x+2y,     t+f ≤ 15.

## Two moment bounds

For ordered distinct rank-four point pairs write e=|intersection|−1, E=Σe and Q=Σe². Exactly 2d entries have e=3, and exactly 2m entries have e=2. Thus Q=E+12d+4m. The Gram trace inequality and E≤5n imply

    6300m + 18900d ≥ 961n² − 20370n.

Let a_i be the number of rank-four points in block i. Counting incidences and pairs gives

    Σa_i = 4n,     Σa_i² = E+n²+3n ≤ n²+8n.

At fixed n,t,f, bound the coordinates above by two on t blocks, four on f blocks and twelve on the rest. Starting them all at zero, add one unit at a time to a smallest unsaturated coordinate until the sum is 4n. This minimizes the square sum: the incremental costs 1,3,5,… increase on each coordinate, and the greedy rule selects the cheapest remaining increment. Empty feasible intervals or degree minima exceeding n²+8n rule out the parameters. The [integer checker](check_population.py) enumerates every allowed x,y,t,f. Its relaxation also allows some of the f blocks to have degree below three. That only weakens the test.

| Number n of rank-four points | Possible d after these necessary tests |
|---:|---|
| 20–24 | 0 through 6 |
| 25 | 1 through 6 |
| 26 | 4 through 6 |
| 27 | 5 or 6 |
| 28 or 29 | none |

For example, with n=28 the Gram inequality before using block degrees requires d=5 or 6. For d=5 the matching needs at least four doubled–singleton matches, and for d=6 it needs at least three. Thus t≥5 in either case. Even giving five blocks two rank-four points each forces the other ten to carry at least 102 incidences. Their squared degrees alone sum to at least 102²/10, exceeding 28²+8·28. For n=29 the same argument gives at least six doubled–singleton matches. The finite checker also treats the intermediate values of n and d.

Any possible cover consequently contains at least thirteen higher-rank points. Above the baseline of four memberships for low points and five for higher-rank points, only n−20 ≤ 7 incidence units remain. This is a restriction on every possible construction. The surviving parameter pairs are necessary possibilities, with no existence assertion.

# Isomorphism classes of five through ten linear four-sets

Each catalogue contains one representative of every family of the indicated size on at most fifteen coordinates, up to relabeling coordinates and reordering the four-sets. The four-sets are distinct, with every pair meeting in exactly one coordinate. Each JSON row is a list of integer masks with bit 0 representing coordinate 0. Any unused labels up to coordinate 14 can be appended as isolated coordinates.

| Four-sets | Labeled transversal codes | Classes with a marked pencil | Classes after forgetting the mark | Classes with no pencil | Total |
|---:|---:|---:|---:|---:|---:|
| 10 | 6,048 | 2 | 2 | 0 | 2 |
| 9 | 9,072 | 2 | 2 | 1 | 3 |
| 8 | 9,072 | 2 | 2 | 1 | 3 |
| 7 | 5,616 | 2 | 2 | 3 | 5 |
| 6 | 1,296 | 1 | 1 | 3 | 4 |
| 5 | 81 | 1 | 1 | 3 | 4 |

## Families with a pencil

Call the four-sets lines and the occupied coordinates points. Every point has degree at most four. Five lines through one point have pairwise disjoint remainders, so a four-set missing that point cannot meet all five. The five concurrent lines alone would occupy sixteen points. For ten lines, every line meets nine others. If all point degrees were at most three, each line could meet at most eight others. Consequently every ten-line family has a point of degree four.

Mark any degree-four point. The four lines through it form a pencil whose remainders are four disjoint triples. Each line outside the pencil misses the marked point and must select exactly one point from each triple. The occupied set is therefore the marked point and the twelve points in these triples. Encode each transversal as a word of length four on three symbols. Two transversals intersect exactly once if and only if their words agree at exactly one position.

The generator enumerates cliques in the graph on the 81 words, following strictly increasing word indices so each labeled clique is generated once. For a marked pencil, every isomorphism permutes its four triples and independently permutes the three symbols within each triple. The generator partitions all cliques into orbits under these permutations and uses the least code mask in each orbit. For each marked class it recovers the marked code at every degree-four point and takes the least of the resulting marked orbit representatives. Unmarked isomorphic families have the same set of marked classes, because an isomorphism carries degree-four points to degree-four points. A shared marked class gives an unmarked isomorphism. This proves both completeness and distinctness of the orbit reduction.

## Families with no pencil

A line in an eight-line family with maximum degree three meets seven others. Its degrees must be 2, 3, 3, 3 because the sum of the four degrees minus four equals seven. The degree-two points pair up the eight lines. Regarding lines as vertices, the degree-three points give triangles partitioning the edges of the complete graph on eight vertices after the matching edges are removed.

For nine lines, every line meets eight others, forcing all point degrees to equal three in a family without a pencil. In the dual graph, the four triangles through a fixed vertex pair up the eight other vertices. Removing these four triangles leaves the same graph as in the eight-line case.

The generator recursively takes the least unused edge and tries every triangle containing it whose edges are unused. It finds eight partitions of the graph with the fixed matching. All belong to a single orbit under the permutations of the four matched pairs and the two vertices in each pair. This proves uniqueness for both no-pencil cases.

For five through seven lines, again view lines as vertices. Each degree-three point gives a triangle, with pairwise edge-disjoint triangles because any pair of lines shares exactly one point. Every edge outside a triangle requires a degree-two point. If vertex x is contained in t(x) triangles, it is in n−1−2t(x) uncovered edges and has n−1−t(x) points of degree at least two on its line. Thus precisely 5−n+t(x) private points must be added. The admissibility conditions are t(x) ≥ n−5 for every vertex, and at most fifteen occupied points. For a packing of T triangles, the occupied point count is n(n−1)/2+n(5−n)+T. These conditions suffice because the displayed reconstruction creates valid four-sets. Isomorphism classes are exactly the orbits of admissible triangle packings under permutations of the n lines. The generator enumerates all edge-disjoint triangle packings in increasing triangle order and finds 660, 160 and 26 admissible labeled packings for seven, six and five lines, respectively.

## Independent check

A single word can be relabeled to 0000, and two words agreeing exactly once can be relabeled to 0000 and 0111. The checker considers every compatible completion of these normalized starters for the pencil families. For families without a pencil, it independently partitions the complete graph on the dual lines into pairs and triangles. It recursively chooses the least uncovered edge and tries either that pair or a triangle using that edge. It prunes when a line has degree so high that even covering its remaining incident edges two at a time would use more than four points. It adds private points once all edges are covered.

The checker tests isomorphism directly by matching lines and their pairwise intersection points. Once all lines are matched, each nonprivate point appears as a pairwise intersection. Matching each line's remaining private points completes the point bijection. The checker matches every enumerated family to exactly one row, verifies that every row is hit, and tests every row for well-formedness, pairwise intersection and distinctness. The counts below follow the row order in each JSON file.

| Four-sets | Pencil families with normalized starter | Labeled families without a pencil |
|---:|---|---|
| 10 | 60, 10 | 0, 0 |
| 9 | 30, 40, 0 | 0, 0, 840 |
| 8 | 24, 18, 0 | 0, 0, 840 |
| 7 | 12, 1, 0, 0, 0 | 0, 0, 210, 420, 30 |
| 6 | 1, 0, 0, 0 | 0, 120, 10, 30 |
| 5 | 1, 0, 0, 0 | 0, 1, 10, 15 |

Run from this directory with Python 3.10 or later.

```text
python enumerate_lines.py
python check_catalogues.py
```

The combined replay on Python 3.14 took 1.438 CPU seconds.

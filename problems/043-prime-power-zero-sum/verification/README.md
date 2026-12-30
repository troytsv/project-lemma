# Checking the choices of positions

From the directory containing [Statement.lean](../Statement.lean), run

~~~sh
python3 -I -B verification/examples.py
~~~

[The program](examples.py) uses only the Python standard library. Keep assertions enabled. Its bit 0 is the paper's position 1.

## Modulo four

In the seven-term example $(1,-1,2,-2,2,2,2)$ every product of more than two factors vanishes over the field of two elements. The longest nonzero products need not work as the first choice. For instance, positions 1 and 2 give $X+X^3$. The empty subset and the pair contribute to the identity coefficient and cancel. Whichever of the five outside positions we set aside, the other four have just the subset sums 0 and 2 modulo four. No subset of the first two positions cancels 2, so even the coset condition fails.

Positions 1 and 3 instead give $1+X+X^2+X^3$. So do positions 2 and 4. Position 5 remains available, and its residue generates the two-element subgroup. Adding position 3 to position 4 gives zero. Adding it to position 5 gives four. The program tests all ten maximum choices with a surviving identity coefficient, then every maximum second choice, spare position and surviving coefficient. The 480 checks count these choices of sets, position and coefficient, with each translate tested inside the loop.

Two other controls illustrate the need for the hypotheses.

- For $(1,-1,-1)$ modulo four, position 1 has nonzero identity coefficient. Neither single addition preserves this, but taking all three positions does. The two remaining terms sum to 2, which position 1 cannot cancel. Testing only one-position extensions would miss the failure.
- Seven copies of 2 give 21 valid pairs, 35 valid four-term choices and 7 valid six-term choices. Every term has order two modulo four, and multiplying its lift by four gives 8 modulo sixteen.

## Two changes of the problem

At rank two modulo two take $(1,0),(-1,0),(0,1),(0,-1),(1,1)$. Exactly three subsets work, all triples. No pair works. Thus requiring exactly $n$ terms changes the answer already at the five-term threshold. If all-zero inputs were allowed, five zero vectors would give no witness at all.

The script also checks the signed coordinate construction and the effect of adding a copy of the first basis vector for seven pairs $(r,n)$. All these finite checks are illustrations. The [general proof](../formal/README.md) covers arbitrary prime powers and ranks.

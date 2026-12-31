# Checking the choices of positions

From the directory containing [Statement.lean](../Statement.lean), run

~~~sh
python3 -I -B verification/examples.py
~~~

[The program](examples.py) uses the Python standard library. Keep assertions enabled. Bit zero denotes position one in the article.

## Two tests on pairs

For the first moduli $(2,4)$ and the second moduli $(4,8)$, all four tests depend only on the two residues modulo 4 and 8. The program considers all 28 allowed terms at each step. It records a set of reachable residues including the empty sum. Three nonzero residues would be witnesses and are forbidden in an avoiding prefix.

Appending one term adds a translate of the previous set of sums. Repetitions are allowed. At a given length we keep only inclusion-minimal sets. If $S$ is contained in $T$, every continuation avoiding the three witnesses from $T$ also avoids them from $S$. Each retained set comes from a real prefix of the same length. Thus the test can decide existence at length nine without storing every list. The signed coordinate example supplies eight avoiding positions.

Replacing eight by twelve changes the answer for all lengths. A copy of $(0,6)$ has order two in both tests. Only even numbers of copies pass the first test, and these pass the second too. With eight, two copies already give a witness. The program also checks a coordinate with trivial first modulus.

## Two equal residues

With first modulus four, second modulus eight and each term even, the admissible terms are 2 and 6 modulo eight. The program tries all eight three-term lists. All give a witness. Three costs of two have total six, but they cannot fit into two separate budgets of three. Two positions do fit, one per sign. The list $(2,-2)$ avoids a witness and $(2,2)$ has one, even though the two lists look identical modulo four.

## Modulo four

In the seven-term example $(1,-1,2,-2,2,2,2)$ every product of more than two factors vanishes over the field of two elements. The longest nonzero products need not work as the first choice. For instance, positions 1 and 2 give $X+X^3$. The empty subset and the pair contribute to the identity coefficient and cancel. Whichever of the five outside positions we set aside, the other four have just the subset sums 0 and 2 modulo four. No subset of the first two positions cancels 2, so even the coset condition fails.

Positions 1 and 3 instead give $1+X+X^2+X^3$. So do positions 2 and 4. Position 5 remains available, and its residue generates the two-element subgroup. Adding position 3 to position 4 gives zero. Adding it to position 5 gives four. The program tests all ten maximum choices with a surviving identity coefficient, then every maximum second choice, spare position and surviving coefficient. The 480 checks count these choices of sets, position and coefficient, with each translate tested inside the loop.

Two other controls illustrate the need for the hypotheses.

- For $(1,-1,-1)$ modulo four, position 1 has nonzero identity coefficient. Neither single addition preserves this, but taking all three positions does. The two remaining terms sum to 2, which position 1 cannot cancel. Testing only one-position extensions would miss the failure.
- Seven copies of 2 give 21 valid pairs, 35 valid four-term choices and 7 valid six-term choices. Every term has order two modulo four, and multiplying its lift by four gives 8 modulo sixteen.

## Two changes of the problem

At rank two modulo two take $(1,0),(-1,0),(0,1),(0,-1),(1,1)$. Exactly three subsets work, all triples. No pair works. Thus requiring exactly $n$ terms changes the answer already at the five-term threshold. If all-zero inputs were allowed, five zero vectors would give no witness at all.

The script also checks the signed coordinate construction and the effect of adding a copy of the first basis vector for seven pairs $(r,n)$. All these finite checks are illustrations. The [general proof](../formal/README.md) covers arbitrary prime powers and ranks.

The four rows of the displayed table are checked entry by entry, including their integer sums. On the avoiding input $(1,-1,2,-2)$ the program confirms both products for every largest set with surviving identity coefficient. Other small checks remove surjectivity, allow a zero first image and decrease the required maximum size by one. For three coordinates modulo four it tracks actual integer sums of the signed list of length 18 and the result of appending the first basis vector.

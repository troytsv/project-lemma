# When reflections wrap around

Take the six residues 0, 1, 3, 4, 10 and 28 modulo 47. Reflecting 1 about 3 gives 5. Reflecting 4 about 28 gives 52, which is also 5 modulo 47. Each ordered pair (a,b) contributes the residue of 2a−b. Reflecting each point about itself counts too.

These six points have no nontrivial three-term arithmetic progression. Their 36 ordered pairs give 30 different values on the integer line, but only 25 modulo 47.

```python
A = {0, 1, 3, 4, 10, 28}
assert all((2*a-b) % 47 not in A for a in A for b in A if a != b)
R = {2*a-b for a in A for b in A}
assert (len(R), len({r % 47 for r in R})) == (30, 25)
```

## Two different cutoffs

At 47, 25 is the minimum. At every prime from 53 onward the minimum is 26, just as it is for six progression-free integers. Yet at 67 the set {0,1,3,21,26,36} ties at 26 and has no integer minimizing shape. Only from prime 71 onward do the four integer shapes give every minimum. This distinguishes the value of an optimum from the structure of its solutions. The [exception table](checks/prime/EXCEPTIONS.md) gives every earlier minimizing class, starting at 19.

## Why removing one point helps

With at most 26 distinct reflections, a counting argument lets us delete a point and leave at most 21 values. At 27 the counting argument alone allows all six deletions to leave 22. The paper studies the pairs responsible for repeated values and rules out that equality case.

For example, take {14,17,26,19,25,0} modulo 37. Erase 14 from **both** positions of the ordered pairs. The value 11 survives because 2·0−26 gives the same residue as 2·14−17. The value 2 disappears. Six values disappear in all, leaving 21. None of the other deletions does better. At 43 the set {0,3,12,5,11,25} gives 28 values and every deletion leaves 22. These examples set limits for a theorem required to work at every prime.

## What the two list counts mean

[Algorithm 1](paper/paper.pdf#page=6) intersects lines obtained by equating two reflections. On a retained line, the reflections still give more than 27 distinct functions, or more than 22 after a deletion. A counterexample would have to make two different functions agree at the chosen point. This gives a second line. The same point rules out rejecting that line, since a collision that holds everywhere on a line also holds at every point of it.

Why test 41 separately? Form E has labels 0, 1, −4, x, x+2 and y. The equalities

- 2·1−x = 2(−4)−0,
- 2(x+2)−1 = 2(−4)−x

give x=10 and 3x=−11. Substitution gives 3·10+11=41, so these parallel lines coincide modulo 41 and are disjoint modulo 43. This is why we cannot use the same intersection test at 41.

The [paper checker](paper/check_paper.py) gives **1,723 lists** after removing duplicates within each of the five forms. Lean takes a different route. If the 25 entries after a deletion give only 22 values, [any 23 entries force a collision](formal/CutSound.lean). The proof uses selected deletions to [locate crossings](formal/Uniform/Crossing.lean) and checks **665 ordered lists**. These include immediate rejections. The [first list in form A](formal/CheckA.lean) is [2, 0, 2, 0, 5, 1], which repeats two labels.

## Finding the sixth point again

For p≥83 the five remaining points of a potential minimum can be put into a catalogue of 144 short integer lists by translation and nonzero scaling. In these coordinates let the missing point be z. Each new reflection is one of z, 2z−b or 2b−z for a surviving b. Old reflections are constants. At least 30 distinct affine functions now give at most 26 values. Two with different slopes agree, so z solves a linear equation whose coefficient has absolute value 1, 2 or 3.

Clearing that coefficient gives six integer labels within an interval of width 72. All their reflections lie within width 216. Above 216, distinct integer values in this interval stay distinct modulo the prime, so the earlier integer theorem applies. The [proof map](solution/CLAIMS.md) and [finite checks](formal/Verified.lean) explain how the smaller primes are covered. The sharp deletion theorem also makes the five-point method available one score higher. The present classification concerns minimizers.

## Why the shapes survive a change of model

[Lev's theorem](https://doi.org/10.1007/s00493-008-2299-8) already gives a model preserving three-term sum equalities over the integers for six points when p>243. A collision 2a−b=2c−d means a+a+d=c+c+b. Hence that model preserves the minimum question. Recovering the affine shapes takes another step.

Label the points by their positions in the four integer examples below, translate the first point to zero and write the others as a,b,c,d,e in that order. Each equation in the table holds on the corresponding integer row and can be written as equality of two sums of three terms, padding with zeros. The same equations therefore hold for the field labels.

| Row | Equations | Scale |
| --- | --- | --- |
| 1 | b=3a, c=2b+a, d=2a+c, e=2c−2a | a |
| 2 | c=2a+b, c=2b−2a, d=a+2b, e=2c−2a | a |
| 3 | 3a=2b, c=2a+b, d=a+2b, e=2c−2a | b−a |
| 4 | c=3a, 2b=c+2a, d=b+2a, e=2d−b−a | c−b |

For instance, in row 3 the equality 3a=2b gives a=2(b−a) and b=3(b−a). Substitution gives the other three labels as 7, 8 and 10 times this same nonzero scale. This explains the earlier large-prime implication. Our proof gives an explicit lift and determines exactly where the exceptional cases end.

## The integer starting point

Take six distinct integers. For every ordered pair \((a,b)\), reflect \(b\)
through \(a\). The result is \(2a-b\). The pair \((a,a)\) contributes \(a\)
itself. If the set has no three distinct points in arithmetic progression,
every result from an unequal pair lies outside the original set. Otherwise
\(b,a,2a-b\) would be such a progression. There are six original points and
30 unequal ordered pairs. How many distinct values can those 30 pairs share?

The answer is **at least 20**, giving **26 reflections** in total. Here is one
set that meets the bound, \(A=\{0,1,3,7,9,12\}\). For instance, reflecting
\(0\) through \(1\) and \(12\) through \(7\) gives \(2\) both times. Besides
the six original points, direct enumeration gives 20 other values.

\[
-12,-10,-9,-7,-6,-5,-3,-1,2,5,6,11,13,14,15,17,18,21,23,24.
\]

Every equality case comes from one of four sets by translation and nonzero
integer scaling. A negative scale reverses the set along the number line.

| Representative | Diameter |
| --- | ---: |
| \(\{0,1,3,7,9,12\}\) | 12 |
| \(\{0,1,4,6,9,10\}\) | 10 |
| \(\{0,2,3,7,8,10\}\) | 10 |
| \(\{0,2,5,6,9,11\}\) | 11 |

These are four distinct classes even when the transformations are allowed
to use rational translations and scales. An integer minimizer can always
be written using integer parameters from its representative. Each
representative contains zero and a pair a unit distance apart. Their images
reveal the translation and the scale as integers.

[Read the preprint](paper/paper.pdf) · [Run the checks](formal/VERIFICATION.md) · [Earlier integer guide](https://github.com/troytsv/project-lemma/blob/six-point-reflections-v1.0.1/problems/019-six-point-reflections/GUIDE.md) · [Contributions](https://github.com/troytsv/project-lemma/blob/six-point-reflections-v2.0.0/AI_DISCLOSURE.md)

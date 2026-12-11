# Why six progression-free points need 26 reflections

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

## Why an unbounded problem has a finite proof

Suppose a six-point set has at most 26 reflections. There is some point you
can remove so that the remaining five points have at most 21 reflections.
To see the averaging behind this, count for each off-diagonal reflection
value how many one-point deletions leave it present. A value made by just
one pair survives exactly four deletions. A value made by \(m\ge2\) pairs
survives at most six, which is at most \(2m+2\). The 30 pairs produce at most
20 values, so the six deletions preserve at most \(2\cdot30+2\cdot20=100\)
off-diagonal values in all. If every deletion had at least 17 off-diagonal
values, the total would be at least 102. Some deletion therefore has at most
16 off-diagonal values plus its five original points.

For five points, the 20 off-diagonal expressions are linear forms in the
four gaps between consecutive points. Each collision gives an equation
among the gaps. If there are at most 16 different values, the collision
equations force the four gaps into a fixed ratio. Checking the ratios
produces 144 primitive five-point lists in increasing order. The largest
diameter in that catalogue is 24. The proof gets this bound from the
collision equations, so the search needs no initial bound on the diameter.

Put the missing point back and call its normalized coordinate \(z\). Every
reflection is an affine function of \(z\), with slope \(-1,0,1\), or \(2\).
The five-point catalogue ensures that each base gives more than 26 distinct
functions. For a particular \(z\) to leave at most 26 values, two of these
functions must meet. Their slopes differ by 1, 2, or 3, so multiplying by six
clears all possible denominators in the candidate list.

For example, the base \(\{0,2,3,7,8\}\) admits the fractional candidate
\(z=-1/2\). The reflection \(2z-7\) then equals \(2\cdot 0-8=-8\). Doubling
all six coordinates gives the integer set \(\{-1,0,4,6,14,16\}\). It is
progression-free and produces 27 reflections, one above the minimum.

## How this connects to Problem 004

Problems 004 and 019 count the same kind of reflection and distinguish
the original points from the off-diagonal values. Problem 004's sharp
five-point results concern prime fields, where distinct integer values
can coincide modulo a prime. It uses reflection growth to study a critical
restricted sumset endpoint. In the integer catalogue here,
\(\{0,1,3,7,9\}\) has the smallest reflection count, 19. This set
occurs inside our first six-point witness when we delete 12. Problem 019
classifies all six-point minimizers by asking for every five-point base
with at most 21 reflections, then checking which sixth points can be added.
[Problem 004](https://github.com/troytsv/project-lemma/releases/tag/sparse-critical-sumsets-v2.0.1)

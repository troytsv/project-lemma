# Covering every group of thirteen with 4,296 fewer lists

There are 4,096 people. Make lists of exactly 2,048 names so that **every thirteen people appear together on some list**. A person can be on many lists. The [construction on pages 3–4](paper/paper.pdf#page=3) gives 18,174 lists. Try one of the 64 difficult cases below, then run the [generator](verification/README.md) to see them all.

## One equation for thirteen names

Number the people from 0 to 4,095 in binary. Split each twelve-bit number into three strings $x,y,z$ of lengths 3, 3 and 6. Append one bit. For each of the first three positions, multiply the bit of $x$ by the corresponding bit of $y$, then sum the products modulo two. Call this bit $x\cdot y$.

A test picks any nonempty subset of the thirteen positions and asks whether the sum there is even or odd. Its two answers give two lists, one for each answer. For any thirteen people there is some test on which all agree. Compare the last twelve people with the first. Each comparison gives one homogeneous linear equation in the thirteen bits that specify a test. Twelve equations leave a nonzero solution.

That gives $2(2^{13}-1)=16{,}382$ lists before checking their sizes.

## Try the test on the first, fourth and last positions

The response is $x_1+y_1+x\cdot y$ modulo two. Fix $x=(1,0,0)$. The two occurrences of $y_1$ cancel and the answer is always one. In this group all 512 people answer one. In every other group there is a bit of $y$ that flips the answer, so 256 people answer one and 256 answer zero.

The list for one has $512+7\cdot256=2{,}304$ people. The list for zero has 1,792. We can add 256 arbitrary missing names to the shorter list. Shrinking the longer list carelessly would lose the guarantee for some groups of thirteen.

Exactly 64 tests give unequal lists. A test without the final bit always splits evenly. So does a test using a bit of $z$. The remaining tests all use the final bit, with eight choices each for the coefficients of $x$ and $y$. In 28 cases the larger list consists of people answering one.

## Keep thirteen together while omitting 256

Split the 2,304 names into 36 cells of 64. For each replacement list, omit four cells. We want any thirteen people to avoid at least one omission. Here is a way to force someone trying to hit every omission to pick at least fourteen people.

| Cells | Rule | Omissions | People needed to hit every omission |
| --- | --- | ---: | ---: |
| First 6 | Make three pairs of cells. Omit any two pairs. | 3 | 2 |
| Next 8 and next 8 | In each group make four pairs. Omit any two pairs. | 12 | 6 |
| Last 7 and last 7 | In each group retain a Fano line and omit the other four cells. | 14 | 6 |
| **All 36** | | **29** | **14** |

An omission only affects the indicated component. In the first component one person misses the omission consisting of the other two pairs. In a seven-cell component, number the cells modulo seven. The lines are the seven translates of $\{0,1,3\}$. Any two cells lie together on a line, so two people still miss the omission complementary to that line. Choosing three noncollinear cells hits every omission there.

The price is 28 extra lists for each of the 64 large sides. This gives $16{,}382+64\cdot28=18{,}174$. The earlier [construction in Morello's Theorem 12](https://hexagonmath.org/pdf/2612.09545v1) gives 22,470 at these parameters. The difference compares constructions. The [lower bound](paper/paper.pdf#page=4) obtained by repeatedly keeping the lists through one person is 16,402.

## Which part scales?

For fixed $g\ge3$, take $g2^m$ people and ask to cover groups of $t=m+g-1$. The leading count is $2^{t+1}$. [Morello's first question](https://hexagonmath.org/pdf/2612.09545v1#page=10) asks how small the excess above this count can be. Keeping his specified family would require exponentially many additions as $m$ grows.

[The general construction](paper/paper.pdf#page=3) takes between $t$ and $2t$ groups, with a different field element as the slope for each group. Every test that splits unevenly leaves exactly one group intact. Only quadratically many tests split unevenly. Each large side can now afford $t+1$ pairwise disjoint omissions of the required size. Any $t$ people miss one. This gives a cubic upper bound for the excess. The smaller example needs the table above because it has only eight groups.

Could sharing a list between repairs beat cubic cost? On six people, seven copies of the same full list need only twenty distinct triples between them. Charging twenty for each copy would count the same work seven times. [Section 4](paper/paper.pdf#page=5) deals with sharing by isolating groups of lists that overlap heavily with a particular side. Under the theorem's hypotheses those groups of lists are disjoint. The proof charges each list at most once.

The resulting cubic lower bound applies when at most $2^{\lfloor t/64\rfloor}$ lists fall outside the tests of a single binary labelling, for sufficiently large $m$. Here the exponent rounds $t/64$ down to the nearest integer. The general construction meets the limit once that integer is at least $\max(2g,g+40)$. The coefficient in the lower bound above the $2^{t+1}-2$ initial lists grows with the number of groups. With $r=\lfloor t/64\rfloor\ge1$, it adds at least $108r^3$ lists for three groups and $324r^3$ for four. This argument starts at strength 64, so it supplies no further lower bound on the example at strength 13. Finding a smaller order among **all** coverings remains open, even for $g=3$.

[Exact finite statements](Statement.lean) · [Proof map and replay](formal/README.md) · [Prior results](PRIORITY.md) · [Verification record](PUBLICATION.md)

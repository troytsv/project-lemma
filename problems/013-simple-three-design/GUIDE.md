# Can eighty tests cover each group of three exactly five times?

Imagine a test suite for sixteen features. Each test activates seven features. You want every group of three features to appear in exactly five tests. Running the same seven-feature test twice is forbidden. For example, the triple consisting of features 0, 1 and 2 must appear five times, regardless of which other four features are active with it. So must each of the other 559 triples. This is a way to picture a **simple 3-(16,7,5) design**. We study the mathematical object; we have no evidence that a real test suite needs these exact parameters.

The arithmetic looks encouraging. A single seven-feature test covers 35 triples. Five appearances of each of 560 triples requires 2,800 appearances, which is exactly what 80 tests provide. Version 6 gives a restriction on any solution. Different tests must share at most five features. The choice of eighty whole tests remains open. [Version 6 paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v6.0.0)

## Why five points cannot be used three times

Imagine you have already chosen the tests `{0,1,2,3,4,5,6}` and `{0,1,2,3,4,7,8}`. These two tests share five features, which the pairwise intersection bound allows. Can you also choose `{0,1,2,3,4,9,10}`? Every two of the three would still share just five. The new theorem says that this choice rules out any completion to a valid suite. The same restriction holds after any relabeling.

To see what goes wrong, set aside the five shared features. The six extra features of the three proposed tests form three pairs. Mark them. The other five features are unmarked. The required triple counts force exactly seven tests to avoid the five shared features entirely. Write a table with those seven tests as columns. In each column record which of the eleven exterior features are missing. Each column has four entries, each marked feature appears in three columns, and each unmarked feature in two.

Suppose the two columns for an unmarked feature share no column with the row of any of four marked features. Among all tests that contain that unmarked feature and exactly two of the original five, count how many of the four test marks each contains. There are twenty such tests and the counts sum to 44. The least possible sum of their squares is 100: sixteen counts of two and four of three. A second group of ten tests contributes at least four more. Yet counting the triples containing the unmarked feature and two of the four marks gives an upper bound of 102 for the same combined square sum. This contradiction forces each unmarked row to meet at least three marked rows. Together with a second counting rule, it leaves five possible patterns for the seven columns. The paper explains why all five fail.

Someone searching for a design can maintain a counter for every five-set and discard a third occurrence immediately. The theorem does not decide whether any suite satisfying all the restrictions exists. [Version 7 proof](formal/PentadCap.lean)

## Why one exchange is impossible

Consider the tests `{0,1,2,3,4,5,6}` and `{0,1,2,3,4,5,7}`. These share six features and differ only in exchanging 6 and 7. If both occurred, group the other tests by how many of the six shared features each uses. The prescribed triple counts fix how often each feature and each pair can appear. Using those counts on tests containing 6, tests containing 7, and tests containing both leaves just four possible arrangements of the group totals. Counts through the eight other features contradict each arrangement.

There is a practical consequence for anyone searching the possible suites. Different tests must differ in at least four features: at least two features occur in the first alone and at least two in the second alone. Deleting any three feature labels from every test cannot make two tests identical. The restricted tests can have different sizes after deletion. The theorem only asserts that all eighty remain distinct. [Lean proof](formal/NoSix.lean) · [Four-row arithmetic check](checks/six_profiles.py)

## What changes if we allow fractions?

Choose the test descriptions that use feature 15 first. Keep 35 of them at full weight. The tests are chosen so that every pair of the other fifteen features occurs five times with feature 15. Among the triples avoiding feature 15, the triple `{0,2,8}` is already covered three times. It needs another two units of coverage from the other tests. A test of weight one-half, for example, contributes one-half to each triple it contains.

The published list gives positive weights to 443 tests avoiding feature 15. Their weights add to 45. They supply exactly the missing weight at every triple, so all 560 triples have total weight five. An ordinary solution would have to supply the same counts using 45 different whole tests outside the original 35. Choosing individual tests or rounding their weights can change several triple counts at once. The construction shows that checking the triple equations with fractional weights can leave this selection step unresolved. [Version 5 paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v5.0.0) · [Exact weights](checks/unbalanced/positive-13.json)

## Can we split a known design in half?

Mathematicians have known a 160-test suite since 1990 in which each triple appears ten times. A tempting idea is to keep the right 80 tests from that larger suite. [Version 1 paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v1.0.0)

## A short reason the idea fails

Select 25 special triples, all containing feature 0. The paper gives a recipe you can write down as five pairs and one permutation of the feature labels. Every test in the larger suite contains an even number of special triples. Some contain none; the others contain two, four or six.

Take any selection of the available tests. Add up the special triples it covers, counting each appearance. The sum must be even because every test you selected contributes an even number. But a successful suite has to cover each of the 25 special triples five times, for a total of 125. The same integer cannot be both even and odd. This rules out every selection at once. There is no need to try all the possible halves of the 160 tests.

## How far the argument reaches

The old suite was constructed by taking two seven-point sets and systematically relabelling them using 80 permutations. This gives another idea: change the two starting tests while retaining the convenient permutation group. We exhausted those possibilities. There are 143 distinct collections of tests generated by single starting sets. A pair of collections gives the desired ten occurrences per triple in exactly twelve labelled cases. The twelve are copies of the same design with different feature numbers, so the same parity contradiction applies to all of them.

Previous work had already shown that any successful 80-test suite would have very limited symmetry. That did not rule out choosing an *asymmetric* half of a highly symmetric 160-test suite. The new result closes that distinction for this particular group. It also gives a local restriction: at every point at least one of the tests in a hypothetical solution must come from outside this larger suite.

## What any 80-test solution would have to look like

Version 2 adds restrictions that apply to every possible 80-test suite. Any four features can appear together in at most four tests. If five features appear together in three tests, look at the two other features in each of the three tests. Those three pairs must be disjoint. The proof counts how often the prescribed triples force a test to meet the five features in zero, one, two, three, four or five places. When the five features occur together three times, those counts leave a parity contradiction if an outside feature occurs twice among the three tests.

Version 2 showed that if two tests shared six features, neither could share six features with a third test. The resulting bound of 40 neighbouring pairs has since been superseded. Version 6 shows that there can be no such pairs. Exchanging any chosen pair of labels in one test either leaves it unchanged or produces a seven-set outside the suite. [Version 2 paper](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v2.0.0) · [Version 6 paper](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v6.0.0)

Now fix four features occurring together in exactly four tests. At most three outside features may occur in exactly two of the four. To see the constraint, imagine choosing four outside features that each recur twice. Count the tests that use just one of the fixed four features, then count how many chosen outside features those tests use. The prescribed triple counts force each such test to use three of the four chosen outside features. A second count gives an incompatible bound on the appearances of the remaining features. This lets a search discard some four-test patterns before trying to complete all 80.

## Choose two useful splits before choosing the tests

Split the 16 features into two groups of eight. Call the split useful when every test uses features from both groups, and for each group at most one test uses exactly one feature from it. Version 3 shows that any successful suite must have at least **735 useful splits** among the 6,435 possible splits. At least **200 unordered pairs** of useful splits differ by exchanging two features between the groups.

The proof gives a score to each split based on how pairs of tests meet its two sides. Useful splits score at most 16, and all other splits score at most zero. Summing first over pairs of tests gives a total score of 11,760, which forces at least 735 useful splits. To count neighbouring splits, list the sixteen seven-feature sets contained wholly in the two halves of each useful split. None can be a test, and neighbouring splits share exactly two of these seven-feature sets. The shared sets force at least 200 pairs.

Suppose two useful splits have sides that share seven features, with one extra feature on each side. A search can fix these seven shared features and the two extra features by renaming them. The paper then excludes one precise profile of the test layers containing neither extra feature, only the first, only the second, or both. In that profile both splits would have 16 tests meeting a selected side in two features, 24 in three, 24 in four, and 16 in five. The proof uses counts on individual pairs of shared features to exclude the four-layer profile. The two total histograms by themselves do not specify those layers.

## What if every group of four were nearly as balanced as possible?

Pick a feature and call it A. Exactly 35 tests contain A. Cross it out of those 35 test descriptions. Every pair of the remaining features now appears together five times, because that pair together with A is a triple of the original suite. But different triples of the remaining features need not turn up equally often. There are 700 appearances to distribute among 455 triples. The closest possible counts would be one and two.

Suppose the counts really were that even. Draw a dot for each of the 35 tests and join two dots whenever the tests have no remaining feature in common. The proof shows that every dot has two neighbours. That alone permits a long loop, or many short ones. But following the loop fixes each next test so tightly that seven consecutive tests would leave too little room to finish the other 28. The only possible picture is **seven separate pentagons**.

This picture connects the test-suite question to an older result about codes. Give each feature a string of seven digits, one for each pentagon. The digits record where that feature occurs on the ring. The strings reconstruct the original tests. Sven Polak classified the possible strings, and Ziba Eslami had already tested whether the resulting neighbourhood could occur in a complete suite. It cannot. So whichever feature you choose as A, some group of four containing it must appear in no tests at all or in at least three tests. That helps a search discard an entire strategy. In the weighted example above, twelve triples on the remaining fifteen features already appear three times in the chosen tests through feature 15. [Version 4 paper and source archive](https://github.com/troytsv/project-lemma/releases/tag/simple-three-design-v4.0.0)

## Why looking at larger suites still makes sense

Suppose a successful 80-test suite existed. Shuffle its sixteen feature names uniformly at random. For any original test and any one shuffled test, the chance they agree is one in 11,440. There are only 6,400 pairs to compare. The average number of matches is therefore less than one. Some shuffle must give zero matches. Combining those two suites would give a simple 160-test suite with ten appearances per triple, split into two valid halves by construction.

A different larger design could still contain the required eighty blocks. The affine exclusion removes one historical construction and all its starter changes under the given group. The intersection and bisection restrictions apply throughout the remaining search. Unrestricted existence remains open. The current paper gives the proofs and points to the Lean checks. [Manuscript](paper/paper.pdf) · [Exact Lean contracts](formal/theorem-contracts.json) · [Publication record](PUBLICATION.md)

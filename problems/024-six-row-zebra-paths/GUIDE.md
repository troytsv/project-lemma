# Why the fortieth jump matters

[Step through the path](paths/walkthrough.html) · [Paper](paper/paper.pdf) · [Earlier work on four rectangles](https://troytsv.github.io/project-lemma/papers/009/)

On a standard chessboard a knight jumps two squares one way and one sideways. A zebra jumps three and two. Put one on a board with six rows and fourteen columns. It can start anywhere. How many different squares can it visit in one trip without repeating a square?

[Page 2 of the paper](paper/paper.pdf#page=2) shows a route. Find 1 at the top left. The next two visits are D2 and F5. Read the numbers in order. The path ends at 80 and leaves four dots. The top row is A and the first column is 0.

## Why stop at 80?

Look at the 40 dark or red squares. Every legal jump touches at least one. Most jumps meet the middle two rows. The only way to avoid both is to jump between B and E two columns apart. In these rows the marks repeat in pairs, so one end of such a jump is always marked.

Suppose there were 81 visits. At most 40 could be marked, so the only way to fit 41 unmarked visits without two consecutive ones is to alternate, starting and ending unmarked. The 40 marks would then occupy the even-numbered visits.

Now imagine a conventional black and white chessboard under the diagram. Every zebra jump changes colour, so every even visit has the same colour. The 40 marked squares include 20 black and 20 white. That rules out 81. Any longer path would have an impossible initial segment of length 81. The diagram settles the other direction by reaching 80.

## Why the jump is always there

Group the 80 visits into 40 consecutive pairs. Every pair must contain a marked square. Since there are only 40, each pair has just one.

A pair that starts on a mark ends off it. The next pair then has to start on a mark too. There is only one possible change in the order. The 20 marks of each chessboard colour put the change exactly halfway through the trip.

Try the four visits 39, 40, 41 and 42 on the printed board. They are A2, C5, E2 and B4. Their pattern is unmarked, marked, marked, unmarked. Another longest path can use other squares, but it must make the same switch at the same time.

## How one optimum becomes millions

[Page 5](paper/paper.pdf#page=5) answers a question posed by Awani Kumar. A 6 × 20 board admits 117 visits, one more than the path in his article. A separator used by Mohd Yusof, Ong and Wong already limits any path to 117. The point is to attain it and retain the option to enlarge the board.

Cut the board between columns 9 and 10. The trip crosses that cut nine times. Insert twelve columns in the gap. Each letter in Figure 3 is a route replacing one crossing. All nine together use all 72 new squares, and the same crossing pattern is available again.

There are at least 136 ways to fill the gap. Page 6 shows two routes differing only in where F14 and C16 occur. The finished path records every choice. Read the runs in the newly inserted strip before taking it out. Repeating that operation recovers the choices one by one. Three insertions grow width 20 to 56, so the 136 choices at each insertion produce at least 136 × 136 × 136 = 2,515,456 different optima.

[Construct one yourself](paths/README.md) or compare the [exact mathematical statements](Statement.lean). The count is a lower bound for a family with one common set of omitted squares. The exact number of all optimal paths is a different question.

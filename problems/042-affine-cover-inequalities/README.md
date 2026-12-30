# Affine set-cover inequalities and lower bounds for covering designs

**042 · [Paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Earlier work](PRIORITY.md)**

How many meetings of 1,900 people are needed so that every group of 37 among 2,000 people attends at least one meeting together? **At least 105.** If every group of 100 must attend together, the lower bound rises to **3,744**. The exact minima may be larger.

## Count the absences

For each person, write down the labels of the meetings they miss. Every label appears on 100 lists, so giving each list weight $1/100$ covers the labels with total mass $L=20$. Any 37 people share a meeting, so their lists cannot cover all the labels. Thus the least number $R$ of lists covering them all is at least 38.

[Theorem 1](paper/paper.pdf) gives a family of inequalities in $R$, $L$ and the number $m$ of labels. It works for arbitrary finite sets at unit cost with nonnegative real weights. At index six it gives

$$
4557R\le5490L+607m .
$$

So $607m\ge4557\cdot38-5490\cdot20=63366$, which rules out 104 meetings. For the larger example [the integer certificate](verification/README.md) uses just one of the inequalities at strength 75, then 25 point reductions with a ceiling at each step.

At strengths 24 and 26 the selected bounds are 32 and 42. A comparison using Chvátal–McDiarmid with point reductions gives 35 and 42, respectively. The paper also shows the comparison with a separate degree-three input and explains when it applies.

## Where equality holds

The first inequality is $21R\le20L+4m$. If every set covers at most four labels, then $m\le4L$ and hence $7R\le12L$. On seven labels, take the complements of the seven Fano lines. Every label occurs four times. Quarters give total weight $7/4$, whereas covering all seven requires three whole sets. The factor $12/7$ is sharp.

## Check the examples and proof

From this directory with Python 3.11 or later run

~~~sh
python3 -I -B verification/physical.py
python3 -I -B verification/comparisons.py
~~~

The [finite checks](verification/README.md) need only the standard library. On Windows use `py -3` for `python3`. The [Lean guide](formal/README.md) gives the clean proof replay, maps the claims to their declarations and explains what the altered-statement tests establish.

[Credits and licenses](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md) · `affine-cover-inequalities-v1.0.0` · 30 December 2026

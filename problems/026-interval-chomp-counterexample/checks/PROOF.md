# A counterexample family for interval Chomp

**Theorem.** Let $a\ge39$ be odd and $S=\langle a,a+1,\ldots,2a-6\rangle$. In Chomp on $S$, the first player wins by choosing $11a-8$.

[García-Marco and Knauer, Conjecture 8.1, p. 393](https://www.numdam.org/article/ALCO_2018__1_3_371_0.pdf#page=24) predict that for each fixed $c$, once $a$ is large enough the first player wins on the interval ending at $2a-c$ exactly when both $a$ and $c$ are odd. For any proposed natural threshold $N$ at $c=6$, take $a=2N+39$. The theorem gives a first-player win above that threshold. The argument is computer-assisted. Its finite calculation uses [a table](certificate.gz) and [one checker](reverse.py). A separate [forward calculation](check.py) checks the same family.

## 1. A move in columns

Keep zero off the board. A move at $x$ removes all points in $x+S$. Taking zero loses immediately. Thus a player can win only by a positive move, and a player facing no positive point loses. This is the poisoned-zero convention of the paper.

The positive elements of $S$ are the interval of generators and all integers from $2a$ on. Indeed, two generators cover the interval from $2a$ through $4a-12$, including a full run of $a$ consecutive integers. Add copies of $a$. In particular the opening in the theorem is legal and leaves finitely many points.

In column $i$, $0\le i<a$, put the integers $qa+i$, $q\ge1$. The first row is missing its last five places. Count these places as filled when measuring height, and never play there. The height $H_i$ is the row of the first missing **playable** place. Since $a\in S$, each remaining column is an initial segment of its playable places.

A move in row $q$, column $i$, replaces every height $H_j$ by

$$
  \min(H_j,q+C_i(j)),\qquad
 C_i(j)=
 \begin{cases}
 0& j=i,\\
 2+[i-j\le5]& j<i,\\
 1+[j-i\ge a-5]& j>i .
 \end{cases}
$$

Here brackets denote truth values. For $j<i$ the first possible positive difference in $S$ is $2a+j-i$ unless it lands in the five gaps immediately below $2a$, in which case one more row is required. For $j>i$ use $a+j-i$ in the same way. Adding $a$ preserves membership. The opening itself gives the uncropped heights $q+C_i(j)$.

For example $a=39$ gives the generators 39 through 72. Playing 421 in column 31 leaves heights

$$
  12^{26}\ 13^5\ 10\ 11^7 ,
$$

where exponents denote repetition. Column 30 keeps 498 because $498-421=77$ is a gap. The first point removed in column 25 is $12\cdot39+25=493$, with difference 72. After the opponent plays 84 in column 6, the point 157 in column 1 survives because $157-84=73$ is another gap. The [direct calculation](example39.py) gives 157 as a winning answer. Shortening the five-column exception by one would remove exactly that point. In a separate line, if the opponent replies to 421 with 498, an answer is 497. [All 420 positive replies](replies39.txt) are given as opponent move followed by one answer.

## 2. Which words need checking?

Let $k=\min_i H_i$ and $h_i=H_i-k$. The first missing playable integer can only decrease during play. In the position after the proposed opening it is $10a+(a-8)$. Therefore $1\le k\le10$, and if $k=10$ there is a zero among $h_0,\ldots,h_{a-8}$. A missing point excludes its entire translate of $S$. Applying the cap formula there gives $0\le h_i\le3$ for every $i$.

Use the following domain $D_k$ of words of length $a$ over $0,1,2,3$.

* The minimum letter is 0, with the preceding restriction at $k=10$. At $k=1$ the final five letters are positive.
* For every $i<j$, impose

$$
  \begin{aligned}
    h_j&\le h_i+1 &&\text{if }j-i\le a-6,\\
    h_i&\le h_j+2 &&\text{if }j-i\ge 6 .
  \end{aligned}
$$

These are exactly the restrictions from adding one generator to an absent place. In the first line add $a+j-i$, in the second $2a+i-j$. Both indices refer to actual missing places. Closure under these additions gives closure under their sums. Consequently the domain contains every descendant, including the empty board. We do not need the converse. Every legal move has $1\le q\le k+2$, $q<H_i$ and a playable place. Its new minimum is $r=\min(k,q)$. The attacked column now has height $q$, and a prior minimum is retained if $k<q$. The new letters are the capped heights minus $r$.

It suffices to label the words by a bit $P$ satisfying

$$
 P(H)=1\quad\Longleftrightarrow\quad
 \text{no legal move from } H \text{ has label }1. \tag{1}
$$

Indeed each move removes at least one point. Induction on the number left identifies label 1 with a losing position. In particular this makes no periodicity assumption about the winners.

## 3. The finite certificate

The gzip file contains ten lines of JSON, one for each minimum row $k=1,\ldots,10$. Each line contains 41 transition tables. A table takes a state $u$ and a letter $h$ to the entry in row $u$, column $h$, numbering from zero. Start in state 1 and accept exactly final state 1. There are 28,523 rows of four integers in total. For $a=39+2n$ read the following table indices from left to right.

$$
  0,\ldots,14\ ;\quad (15,16)^n\ ;\quad17,\ldots,40 .
$$

The last 24 tables are always the last 24 columns. When one of them has index $j$ its physical column is $j+a-41$. In particular index 33 corresponds to $a-8$, and indices 36 through 40 are the last five. All copies of the repeated pair are disjoint from the first five and last seven positions.

The opening word at $k=10$ is

$$
  2^{a-13}\ 3^5\ 0\ 1^7 .
$$

The first fifteen 2s take state 1 to 171. Two more 2s under tables 15 and 16 send $171\to176\to171$. The last 24 letters $2^{11}3^5 0 1^7$ take 171 to 1. This proves acceptance of the opening for every $n$. The harder part is to verify (1) on all plays.

## 4. Checking (1) from right to left

For a fixed table and letter $v$ let $T_v^{-1}(Y)$ be the set of states sent into $Y$. The checker represents a set of states as the integer with the corresponding bits set. Bit 1 has value 2. Starting with the empty suffix, the accepting set of states is $\{1\}$. When prepending a letter, take the inverse image at that letter. The following extra sets check the possible moves without enumerating the words.

For each possible attacked row $q=1,\ldots,k+2$, use the tables for $r=\min(k,q)$ on the prospective child. Store twelve state sets per suffix. Write $H=k+h$ for the next height to be prepended. In this paragraph we index a position by its physical column $j$.

1. For $e=0,\ldots,5$, $R_e$ tests the suffix with heights capped at $q+1$, allowing $q+2$ in the last $e$ columns of the entire word. Initially all six sets equal $\{1\}$. Pull each set back through the child letter $\min(H,q+1+[j\ge a-e])-r$. These tests apply when the attack lies to the left of the suffix.
2. For $d=0,\ldots,5$, $B_d$ tests whether an attack *inside* the suffix can lead to acceptance, at distance $d$ from its start, grouping all distances at least five into class 5. Initially all six are empty. If a move here is legal, the new $B_0$ is the inverse image of the **old** $R_{\max(0,5-j)}$ at letter $q-r$. Otherwise it is empty. This handles the wrap at the right end.
3. For an attack farther right, the distance grows by one when a letter is prepended. Old classes 0 through 4 give new classes 1 through 5 by inverse image at $\min(H,q+3)-r$. To new class 5 also add the inverse image of old class 5 at $\min(H,q+2)-r$. These are precisely the two left-hand caps in Section 1.

The uncapped parent set and all these child sets travel together. The remaining information checks Section 2. In the code, stage $j$ stands in for the physical column. Thus the tests for the first five columns are unchanged, while the last $e$ columns begin at stage $41-e$ for $1\le e\le5$. Record the maximum letter ignoring the last $e$ columns, for each $0\le e\le5$, using 0 for an empty maximum. For a new physical column $i$, the first inequality only concerns later columns through $i+a-6$. Use the maximum with $e=\max(0,5-i)$. Record the distance to the rightmost zero capped at five, or its absence. When prepending 3 a previous distance of at least five violates the second inequality. This is the only possible violation of that inequality. One flag records a zero in the required range. Exclude zero in the last five places at $k=1$.

At a given stage, equal suffix records give equal updates for each prepended letter, including the same legal moves in the new column. This follows directly from the inverse images. Thus one can keep a set of records. Starting with the empty suffix, apply all permitted letters at each step in the following order.

* Read fixed indices 40 down to 17, obtaining a set $U$.
* Let $F$ apply indices 16 and 15, in that order. Repeatedly adjoin $F(U)$ to $U$ until no new record occurs. It suffices to apply $F$ to the latest new records since $F$ distributes over union.
* Read 14 down to 0 on the union. Keep only records with the required zero. Check that state 1 lies in the parent set exactly when it lies in none of the attack sets $B_d$ for any row.

This union is exactly the union over **every** number $n$ of inserted pairs. The initial set accounts for $n=0$, each application adds one pair, and a closed set containing the initial set contains all iterates. Every record consists of bounded integers and subsets of finite state sets, so the union stabilizes. Stages 15 and 17 have the same input state space, and the updates in the middle use no absolute position test that can vary between copies. The finite stopping test therefore certifies all odd widths at once.

| $k$ | After fixed suffix | New records in successive pair steps | Final records with a move to label 1 | Final records labelled 1 |
|---:|---:|:---|---:|---:|
|1|923|0|474|43|
|2|21,913|6, 0|1,092|72|
|3|31,927|235, 0|658|21|
|4|24,394|27, 1, 0|917|74|
|5|35,793|0|751|25|
|6|26,684|218, 62, 0|644|6|
|7|2,805|21, 10, 0|401|12|
|8|9,182|3, 0|1,373|61|
|9|63,596|0|1,440|72|
|10|35,559|501, 305, 142, 3, 0|685|5|

Many positions give the same record. The two rightmost columns count distinct records. The [calculation](reverse.py) checks the equivalence separately on each record, with no failures. This proves (1). The opening leaves label 1, proving the theorem. The program also compares each line with this table after computing the closure. See the [replay guide](README.md).

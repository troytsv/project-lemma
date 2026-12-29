# Two-player Tower of Hanoi with compulsory moves on three pegs

**Problem 023 · Version 1.0.0 · 29 December 2026**

[Planned article page](https://troytsv.github.io/project-lemma/papers/023/) · [Five-page paper](paper/paper.pdf) · [Theorem statements](Statement.lean) · [Proof map and checks](VERIFICATION.md) · [Source and priority](PRIORITY.md) · [Edition record](PUBLICATION.md)

## What can the second player force?

Start with a single tower on peg 1. The players alternate moving an exposed disk to an empty peg or onto a larger disk. They may move the same disk on successive turns. In such a run, repeating a board is illegal. If any remaining move puts a disk directly on the disk one size larger, choose one of those moves. All ties are allowed. Under normal EC5 the player who completes a tower on any peg after the smallest disk has moved wins. An endless play is drawn.

Chappelon, Larsson and Matsuura gave two- and three-disk examples in [§7.2 of their v3 preprint](https://arxiv.org/pdf/1503.03345v3#page=14) and asked for the general outcome. The opening example counts the board before the first move. Whether a later switch of disks also counts its preceding board is implicit. Here are the answers for three pegs.

| Number of disks | Count the preceding board in every run | Count it at the opening, omit it on later switches |
| --- | --- | --- |
| One | First player wins | First player wins |
| Two | Second player wins | Second player wins within four moves |
| Three or four | Second player wins | Second player wins within six moves |
| Five or more | Neither can force a win. Both can avoid losing. | Second player wins within six moves |

**Four and six are sharp in the last column.** Count both players' moves from the opening. The second player can meet those deadlines against every response, and the first player can prevent an earlier second-player win. Only the start of a new run changes. During a run, both conventions forbid revisiting a counted board.

### One board, two different choices

Read a board from the smallest disk to the largest. The digits are peg numbers. From `11111`, disk 1 goes to peg 2 and then disk 2 goes to peg 3. At the second move the disk changes.

```text
                    disk 1            disk 2
         11111  ------------> 21111 -----------> 23111

Boards counted on turn 3
  Theorem 1                   21111              23111
  Theorem 2                                      23111
```

Under Theorem 1, reversing disk 2 onto disk 3 would repeat `21111`. Disk 1 must land on disk 2. Under Theorem 2 both placements have priority and both are legal.

Follow that second rule. If disk 1 goes to peg 3, the second player can move it straight back. The next two moves are forced.

```text
                 disk 1     disk 1     disk 2     disk 1
          23111 ------> 33111 -----> 23111 -----> 21111 -----> 11111
```

At the second occurrence of `23111`, returning to `33111` would repeat a board of this same run. Only disk 2 can make a legal priority move. Disk 1 then completes the tower on the starting peg. The other third-turn choice leads to completion on turn four. The [worked example](checks/history.py) checks both histories, including the extra legal option on turn four. [Readiness.lean](formal/Readiness.lean) checks the five-disk move lists.

The first player can also delay. With at least three disks, put disk 1 on peg 2. If the reply sends it to peg 3, put disk 2 on peg 2, leaving `321…`. If the reply sends disk 2 to peg 3, put disk 1 on it, leaving `331…`. The second player cannot finish either board in one more move. The [proof of the exact deadlines](formal/Tempo.lean) allows each policy to use the entire history.

### Why the five-disk game controls larger towers

When disk 5 and all larger disks are on one peg, the larger disks stay covered. Read only the first five disks. If disk 5 leaves the stack, play can continue but cannot finish until it returns to alignment. At that return the largest stack and disk 5 must both be exposed. The four smaller disks therefore sit on the third peg. Disk 5 must also start a fresh run or the move would repeat a board. The six orders of the pegs now give all the possible return positions, including the history required for subsequent moves.

Figure 1 on page 4 shows this step. On page 5, rows 7 and 8 illustrate the two duties of a strategy certificate. Supply a legal choice on your own turn and cover every legal reply on the opponent's. Protecting both players rules out both forced wins. The proof also constructs a single infinite play compatible with both strategies.

The claims concern normal play on three pegs. The exact deadlines apply to the changed rule only. The paper does not address other peg counts or scoring games. It follows the accessible v3 text and corrects the three-disk example on that version's page 15. The full journal text has not been compared. Historical priority is unresolved.

## Replay from the source tree

Keep the top-level `tools/` directory beside `problems/`, as in the source ZIP. From this problem directory run the following with Python 3.12 and the official Lean 4.36.0 binary on PATH. On Windows use `python` in place of `python3` if appropriate.

```sh
python3 -I -B checks/test_physical.py
python3 -I -X utf8 -B formal/verify.py
```

The proof needs only Lean's standard distribution. To select an executable, append `--lean` and its absolute path. No network, Mathlib, compiled proof files or prior run outputs are required. See [verification](VERIFICATION.md) for the manuscript build, exact imports and test limits.

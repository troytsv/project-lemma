# Verification of the two EC5 theorems

The [paper](paper/paper.pdf) uses the same priority rule throughout. First discard moves repeating a counted board. Then, if any legal move places a disk on its immediate larger neighbour, retain exactly those moves. The two theorems differ only in whether the board immediately before a later switch belongs to the new run. Both count the initial tower. The [source comparison](PRIORITY.md) explains what the original examples establish.

## From physical play to the statements

[Physical](formal/Physical.lean) describes the actual moves. [Play](formal/Play.lean) allows strategies on full histories. Protection concerns every compatible legal prefix. A protected player must choose a legal move on each active turn and leave every legal opposing choice available. An infinite play alone would prove neither the absence of forced wins nor the existence of both protecting strategies.

[PublicationSpec](formal/PublicationSpec.lean) imports [Readiness](formal/Readiness.lean) and [Tempo](formal/Tempo.lean). The [inventory](formal/theorem-contracts.json) gives the expected propositions. [Statement.lean](Statement.lean) exposes those same propositions in a separate file. The check compares each independently stated type with the indicated proof and also checks the statement file. It shares the underlying Lean types and history predicates. All theorem names below are in EC5. Printed peg and disk numbers start at one. Lean's indices start at zero.

| Location | Contract | Actual theorem | What the check establishes |
|---|---|---|---|
| p. 1, Theorem 1 | theorem-one | Game.classification | Both winning equivalences and the exact draw range. For each draw neither can force a win, both can prevent a loss and the strategies admit a common infinite play. |
| pp. 2, 5, Theorem 2 | switch-tempo | HistorySpec.fastest | For every size at least two and every natural deadline, a second-player strategy meets that deadline exactly when it is at least four for two disks or at least six for three or more. |
| p. 2, Theorem 2 | switch-single | HistorySpec.single | A legal opening exists with one disk, and every legal opening finishes. |
| pp. 2, 5, Theorem 2 | deadline-play | HistorySpec.deadline_play | Meeting a deadline ensures progress, the correct winner for every terminal prefix, freedom of legal first-player play and no compatible infinite play. |
| pp. 1–2, comparison from five disks | theorem-two | HistorySpec.verified | For each size at least five, the original game is drawn and a strategy in the changed game guarantees a win by turn six using only disks 1 and 2 on every compatible play. |
| p. 3, Lemma 3 | lemma-three | Supplement.unfinished_has_move | Every reachable unfinished position of positive size has a move under the first rule. |
| p. 3, Lemma 4 | lemma-four-opening | Cert.five | The opening protects either role at five disks. |
| p. 3, Lemma 4 | lemma-four-returns | Audit.arrivals | Every permutation of the three distinct pegs gives a reachable arrival. Every reachable state with that view protects either role. |
| pp. 1, 3 | physical-legality | Contract.rules | Repetition and placement filters precede priority. |
| p. 1 | actual-priority | Contract.neighbor_exposed | The adjacent larger disk at the destination is exposed. |
| p. 1 | whole-history | Contract.transition | Physical board update, previous board, last disk, smallest-disk marker, alternating player and full reverse history. |
| p. 1 | switch-retention | Supplement.switch_rule | The incoming board starts the new run, forbidding reversal. |
| p. 2 | switch-deletion | SwitchTest.switch_only | Same opening and consecutive moves. Only an actual change of disk forgets its preceding board. |
| pp. 2, 5 | physical-altered-prefix | HistorySpec.history | Literal changed-rule histories and the implemented histories coincide. |
| pp. 1, 5 | no-pass | Audit.faithful | Every opposing legal move remains permitted. On the protected player's unfinished turns a legal choice is uniquely specified. |
| pp. 1, 3 | common-play | Game.common | Two protecting policies yield one infinite play compatible with both. |
| pp. 2, 5 | six-no-infinite | Audit.changed | For each size at least five, some second-player strategy under the changed rule keeps every compatible prefix to at most six turns, with no wrong winner or dead end. No infinite path obeys that strategy. |
| p. 3 | physical-actions | exact_moves | Every listed action is legal and every legal move is listed on coherent histories. |
| p. 4 | project-all | physical_project | For more than five disks on a reachable aligned board, projecting to five disks preserves and reflects every legal action. |
| p. 4 | fresh-return | return_shape | In the same size range, returning from a reachable separated position to alignment moves disk 5 in a new run. The four smaller disks are together on the third peg. |
| p. 4 | return-projection | return_key | Under the return hypotheses, the projected board and current run agree with a certified arrival. |
| pp. 3, 5 | closure | Cert.closed | The certificate checks every required opponent action and supplies one legal response on a protected turn. |
| p. 2 | opening-refusal | Contract.return_ban | The worked two-disk opening. Returning is illegal, continuing to the third peg is legal. |
| Reader guide | switch-diagram | Audit.diagram | Two different legal lists after the first switch, a legal unused disk-3 option and the same-run refusal on turn five. |
| p. 2 | three-correction | Audit.threeCorrection | The boards used before turns five and eight are reachable. Both fifth choices are legal and only the corrected last move is legal from the first branch. The printed last move does not finish. |
| p. 3 | small-bounds | Audit.smallBounds | Actual strategies keep all compatible prefixes within 1, 4, 10, 20 turns at the four small sizes. No optimality assertion. |
| p. 5, named declaration | main-bundle | manuscript | The main classification, every switch and liveness as one named theorem. |

## Why the deadlines are exact

The older contract `theorem-two` supplies an upper bound from five disks on. The exact result has a separate name, `switch-tempo`. It measures the total number of moves by both players. Read [HistoryGate](formal/HistoryGate.lean) for the physical definition. A move by the first player is unrestricted except for the game rules. The policy selects the second player's move. Every compatible prefix must end in the required win by the deadline or leave both time and a permitted next move. A strategy that stops responding cannot qualify.

In [Tempo](formal/Tempo.lean), `of_check` turns a finite winning tree into a history-dependent policy. The lower bound uses `Delay`. A first-player choice must survive, and every legal second-player reply must allow the next delay. The base is an unfinished first-player turn. Any proposed winning policy reaching that turn still needs at least two moves. Its progress condition supplies a reply even in the universal branch of the delay test. The proof checks sizes two through five directly. For more than five disks it transports the five-disk delay using [Match.next_four](formal/Transfer.lean), which preserves the matching positions through moves of the first four disks. It uses the earlier two-disk movement restriction only for the chosen winning strategy. The lower bound allows every competing policy.

## Graphs and certificates

The [physical tests](checks/test_physical.py) replay two game implementations and regenerate the tables. For one through five disks the main rule gives 3, 9, 59, 215 and 689 reachable positions with 2, 10, 76, 298 and 970 directed moves respectively. The five-disk [certificate](formal/Region.lean) uses just 317 positions. Pairing each with the role to protect gives 440 obligations, including 239 choices on protected turns and 201 checks covering every opposing move. A position can occur under both roles. Two of the 201 checks are terminal. For Table 3 sort surviving pairs by board word, last disk, visited mask and flag, with opponent first. Rows are numbered from zero. The six arrivals have separate legal routes in [Routes](formal/Routes.lean). Projection and return, rather than extrapolation from larger finite samples, justify the unbounded result.

For the changed rule, the strategy visits 17 prefixes with 22 legal moves at each tested size (5, 6, 7, 12, 31, 100). It uses 16 edges and reaches four winning leaves. The six unused choices belong to the player following the strategy. The unrestricted changed-rule graph has 36 positions and 54 moves at each of five and six disks. [The deadline check](checks/deadline.py) considers every deadline from zero through seven at sizes one through seven. It compares whole-board play with two graph descriptions, tests both delaying responses and checks an alternative third move that permits an early finish. These finite tests are separate from the general proof.

## Reproduction

Use the [guide commands](README.md#replay-from-the-source-tree) from this directory with the repository tools present. The [driver](formal/verify.py) lists all 27 modules in build order. It uses a fresh object directory and the standard distribution of Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). The referee checks 1,103 kernel declarations and 27 exact contracts, allowing only propext, Classical.choice and Quot.sound. The 55 source axiom reports are a narrower check.

There are 20 [example probes](checks/negative.json) and 27 [changed statements](formal/alterations.json), one per contract. Among other changes these remove the four-disk endpoint, replace six by five, omit the preceding board on a main-rule switch or substitute the printed last move. The driver requires the expected diagnostic for each test. A timeout or missing name is a test failure.

A rejected match detects a change in the proposition. It need not refute the new statement. For example, the altered `main-bundle` replaces the switch-retention conjunct by the switch-deletion theorem for the other rule. Both switch results are true, but the altered bundle is no longer the one proved by `EC5.manuscript`.

From paper/ run the following with a TeX installation including booktabs and BibTeX.

```sh
xelatex -no-shell-escape -halt-on-error paper
bibtex paper
xelatex -no-shell-escape -halt-on-error paper
xelatex -no-shell-escape -halt-on-error paper
```

An alternative is Tectonic with a cached bundle and the environment variable `SOURCE_DATE_EPOCH=1798502400`. Run `tectonic --untrusted --only-cached --keep-logs --keep-intermediates paper.tex`. With pypdf and pypdfium2 available, run `python3 -I -B checks/check_paper.py` from this problem directory for the archived PDF. This checks the intended edition link, without retrieving it.

The [workflow](../../.github/workflows/three-peg-hanoi.yml) describes the hosted jobs. The [archive check](checks/audit_exact_archive.py) compares the package with the selected Git tree and binds a supplied referee receipt to the exact source ZIP. See the [edition record](PUBLICATION.md) for review status. Performance, graph sizes and reader checks are reproducibility observations.

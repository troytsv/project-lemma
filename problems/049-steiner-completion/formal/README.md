# Checking the Steiner completion theorem

Start with [the statement sheet](../Statement.lean). For $k>t$, a packing $P$ of $k$-subsets of a point set $V$ covers each $t$-subset at most once. Its leave $E$ consists of the uncovered $t$-subsets. A completion contains every member of $P$, uses the same points and covers each $t$-subset exactly once. All these families are finite sets. Write $v=|V|$ and $p=|P|$. The usual divisibility conditions say $\binom{k-i}{t-i}\mid\binom{v-i}{t-i}$ for every rank $0\le i<t$.

| Entry in the sheet | What it checks |
| --- | --- |
| `claim_short_ranks` | For $m<t<k$, the exact equation $(p+m)\binom{k}{t}=\binom{v}{t}$ and the divisibility tests at ranks $1$ through $m$ suffice for a unique completion. |
| `claim_short_packing` | For $m<t$ with the usual divisibility conditions, assume $p+m=\binom{v}{t}/\binom{k}{t}$. The unique completion adds exactly $m$ blocks. |
| `claim_packing_pairs` | With the same size and divisibility assumptions at $m=t\ge 2$, check each $(t-2)$-set whose link needs exactly two blocks. Each missing pair outside the anchor must occur once in the two blocks through the anchor and every other outside pair zero times. Completion is equivalent to passing all these tests and is unique when possible. |
| `claim_packing_path` | At $m=t\ge 2$, use the exact size equation and divisibility at ranks $1$ through $t-1$. Every valid chain gives the correct answer, and a chain exists. |

For the exact size equation in the paper, `claim_added_count` gives the count of new blocks directly. At $m=t$, `claim_decision` and `claim_determined` give the pair criterion and uniqueness without dividing by $\binom{k}{t}$. The two quotient statements in the table use divisibility at rank zero.

In [SteinerBridge](SteinerBridge.lean), `residual_identity` counts old and uncovered incidences through the same subset. [SteinerThreshold](SteinerThreshold.lean) removes the old blocks from a completion and restores them to a solution of the leave. For the corresponding results with $E$ given directly, see `claim_short_leave`, `claim_early` and `claim_leave_pairs`.

## How the chain works

At $m=t\ge 2$ start with the leave, an empty anchor, $s=t$ and $w=k$. The anchor $A$ stays inside every row and block. The remaining rank $s$ and width $w$ count only points outside it. When $s>2$, a point outside $A$ is eligible if it occurs in $(s-1)\binom{w-1}{s-1}$ rows. If there is none, the answer is yes. Otherwise choose any eligible point, add it to $A$, retain the rows through it and reduce both parameters by one.

At $s=2$ the free width is $q=k-t+2$. Choose a vertex of degree $q-1$. Test whether the vertex and its neighbors form a clique. In the eight-point example, changing one old block from $0246$ to $0124$ changes the link at $0$ from two triangles sharing a vertex to a six-cycle. Vertex $1$ in the cycle needs edge $35$, but $035$ is already covered by $0356$. Vertex $7$ has degree zero and cannot serve as the test vertex.

| Proof files | Step to inspect |
| --- | --- |
| [Anchored](Anchored.lean), [Slots](Slots.lean), [Gluing](Gluing.lean), [AllWidths](AllWidths.lean) | Forced blocks, agreement of point lists, saturation of the incidence counts and induction on the number of missing blocks. These also justify early success. |
| [PairLink](PairLink.lean), [PairSingle](PairSingle.lean), [PairGlobal](PairGlobal.lean) | Restriction, the one-point lift using only point and facet divisibility (`claim_one_lift`), and the criterion using all pair links. |
| [PairEnd](PairEnd.lean), [PairPath](PairPath.lean) | Existence of a test vertex (`claim_terminal_point`), the neighborhood test (`claim_terminal`) and both directions of the single-chain rule. The relation `follows` describes permissible choices and their answers. |
| [ThresholdCases](ThresholdCases.lean), [PairEndCases](PairEndCases.lean), [PairAnswers](PairAnswers.lean) | Both eight-point packings, their links and their answers. The isolate demonstrates why the degree hypothesis matters. |
| [SteinerCases](SteinerCases.lean), [SteinerPlane](SteinerPlane.lean) | A failed point condition on four labels, examples on seven labels and the recovery of $\{0,1,3,9\}$ on thirteen. Compare `floor-below` with `floor-at-threshold` in ThresholdCases to see why integer division requires care. |

## Replay

Use Python 3.11 or later without optimization. Start from a clean source checkout, including the license and the four publication scripts under `tools/skills/project-lemma-publication/scripts`. Keep old Python bytecode and unrelated import packages out of these script directories. The `-B` flag prevents writing bytecode but still permits reading it.

The [toolchain](lean-toolchain) is Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [manifest](lake-manifest.json) fixes nine dependencies, including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No other paper is imported.

From this directory, a POSIX shell with that toolchain can populate the upstream cache and run the checks as follows.

~~~sh
set -eu
work=$(mktemp -d)
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 -u replay.py --output "$work/proof"
~~~

For offline use, supply the absolute Lean executable and a directory of detached package checkouts with their compiled libraries. On Windows substitute `py -3` for `python3`. Use two new output paths outside the problem and the package cache.

~~~sh
python3 -I -B -X utf8 replay.py --lean /path/to/lean --packages /path/to/packages --preflight
python3 -I -B -X utf8 replay.py --lean /path/to/lean --packages /path/to/packages --probe /new/path/imports
python3 -I -B -X utf8 -u replay.py --lean /path/to/lean --packages /path/to/packages --output /new/path/proof
~~~

Only `--output` runs the full proof. The [source inventory](sources.json) fixes the inputs, direct imports and order. The driver builds sixteen proof modules and [Paper049](Paper049.lean) from source. It trusts the installed compiler and cached upstream libraries at the stated revisions. The import probe also runs the [finite examples](../verification/examples.py) from the problem directory.

The [54 contracts](theorem-contracts.json) consist of 37 general statements and 17 concrete ones. The shared referee compares the contract text and the statement sheet with the compiled declarations. As in Paper 047, the closed statements for general results use `α : Type`. Each proof in Paper049 calls the original theorem directly. A second check compares both the closed types and the original `α : Type u` types in both directions in the kernel. Each [specified alteration](alterations.json) must elaborate and fail the corresponding equality checks. An altered type need not be a false proposition.

[Model.lean.in](audit/Model.lean.in) checks the definitions, data and seven internal steps. These include the point budget in the lift, the last block, and the two directions relating a leave to the old packing. Six clients include [an independent account of a path](audit/ClientPath.lean.in). Five further clients make 38 deliberate errors. Each must produce its exact diagnostic log, including [the six path errors](audit/WrongPath.expected).

[Inventory.lean.in](audit/Inventory.lean.in) walks the compiled declarations. [The evidence reader](evidence.py) checks ownership, paths through the proof bodies and the library dependencies against the referee. Only `propext`, `Classical.choice` and `Quot.sound` are allowed as axioms. The replay follows the proof and evidence layout of Papers 043 and 048. Inspect `receipt.json` alongside `build.jsonl`, `objects.json`, `tests.jsonl`, `referee.log` and `checks/` in the new proof directory. The receipt covers the run and its inputs. Release authentication is separate.

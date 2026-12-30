# Checking the prime-power theorem

Read [the first two statements](../Statement.lean) first. They quantify over every function from $N$ positions to integer vectors of dimension $r$. Each position has some coordinate indivisible by $n=p^a$. A witness is one nonempty finite set of positions whose sum is divisible by $n$ in every coordinate, with at least one coordinate indivisible by $n^2$.

The [definition](PPSpec.lean) uses `Fin N` and `Fin r`, both indexed from zero. Repeated vectors cause no identification of positions. The [integer proof](PPInteger.lean) gives
$$
  \text{every admissible input of length }N\text{ has a witness}
  \quad\Longleftrightarrow\quad 2r(p^a-1)+1\le N
$$
for every prime $p$, positive $a,r$ and natural $N$. It derives the least **positive** length from this equivalence.

## Running the verifier

Use Python 3.11 or later with assertions enabled. Keep the repository layout including the license and the publication scripts under `tools/skills/project-lemma-publication/scripts`. The [toolchain](lean-toolchain) is Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [manifest](lake-manifest.json) locks nine package revisions, including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

In a POSIX shell at the repository root, check the [file digests](../MANIFEST.sha256), then use a new working directory outside the problem and its dependencies.

~~~sh
set -eu
sha256sum -c problems/043-prime-power-zero-sum/MANIFEST.sha256
cd problems/043-prime-power-zero-sum/formal
work=$(mktemp -d)
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 -u replay.py --output "$work/proof"
~~~

The cache request targets the thirteen direct Mathlib imports and their dependencies. With a populated cache, you can instead run offline from `formal/`. Substitute the full Lean executable and the directory of the nine detached package checkouts. Give each output a fresh path. On Windows use `py -3` in place of `python3`.

~~~sh
python3 -I -B replay.py --lean /path/to/lean --packages /path/to/packages --preflight
python3 -I -B replay.py --lean /path/to/lean --packages /path/to/packages --probe /new/path/imports
python3 -I -B -u replay.py --lean /path/to/lean --packages /path/to/packages --output /new/path/proof
~~~

Only `--output` performs the full check. The earlier commands check inputs, identify cache targets, test the installed tools and load the upstream imports in isolation.

## Proof and statement correspondence

| [Statement](../Statement.lean) | Where to look |
| --- | --- |
| `least-length`, `all-lengths` | [PPInteger](PPInteger.lean) gives `prime_power_least` and `prime_power_iff` with the same integer predicate. |
| `upper` | [PPInteger](PPInteger.lean) reduces coordinates modulo $n$ and $n^2$. For each term its second residue multiplied by $n$ is nonzero. |
| `shorter` | [PPLower](PPLower.lean) embeds the positions into the signed coordinate example for **any** $n>1$ and $N\le 2r(n-1)$. |
| `length-limit` | [PPBound](PPBound.lean) replaces factors one at a time and uses the vanishing of each coordinate factor to the power $p^a$. |
| `all-opposites` | [PPAnchor](PPAnchor.lean) proves the coefficient identity by induction on the outside subset. The conclusion chooses one $T$ before quantifying over all outside subsets. |
| `opposite-cosets` | [PPAnchor](PPAnchor.lean) obtains one distinguished position $i$ and all the translates $x+h b_i$. Representatives on the first side omit $i$ and avoid $T$. |
| `lifting` | [PPCoset](PPCoset.lean) compares representatives with a common cancelling set. The two additive groups can be arbitrary. The hypotheses include $n b_i=0$ and $n g_i\ne0$ for every position. |

[Paper043](Paper043.lean) imports the entire proof and specializes the universes of the four auxiliary statements to zero for the shared referee. The four integer theorems use their original names. [Levels](checks/joint/Levels.lean.in) compares all eight original theorem types to the stated propositions at their full universe levels, then uses each theorem directly. [Changed](checks/joint/Changed.lean.in) asks the kernel to distinguish the [eight alterations](bindings.json). This tests type identity. A different type alone does not establish that the altered proposition is false.

## Evidence in the output directory

- `build.jsonl`, `objects.json` and the compiler logs link the [source inventory](sources.json) to a fresh object tree and the parent objects read at each step.
- `referee.log` records the [direct contracts](theorem-contracts.json), all module declarations and the comparison against [Statement.lean](../Statement.lean). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [expected axiom lines](expected-axioms.txt) are verifier inputs.
- [Inventory](checks/joint/Inventory.lean.in) records the owners, types, proof bodies and upstream references of the declarations. [The evidence check](evidence.py) follows the proof of the least length through both inequalities. It also checks the declarations outside that dependency closure.
- [Literal](checks/joint/Literal.lean.in) applies the integer theorem and tests both thresholds at $(r,n)=(3,4)$ and $(2,25)$, the empty input, a nonunit example and the failure of requiring every coordinate to survive. The [Python checks](../verification/README.md) supply no proof hypotheses.
- `tests.jsonl` and `receipt.json` record which tests ran on those objects and identify their output files by digest.

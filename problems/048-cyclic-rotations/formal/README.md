# Checking the binary rotation theorem

Open [Statement.lean](../Statement.lean) at `claim_rotations`. For each natural number $a$, let $M=2^a$ and $n=3M$. A subspace $U$ covers if each binary word $x$ has a shift $0\le j<n$ and a word $u\in U$ with $x_i=u_{i-j}$ at **all** coordinates. The theorem bounds the codimension of every such $U$ by $\min(M,3)$ and gives a covering subspace with equality. This gives $1,2,3$ at lengths $3,6,12$ and $3$ for every subsequent length in the family.

The formulation in `claim_original` asks for $i\mapsto x_{i+s}$ to belong to $U$ for some natural $s$. Taking $j=s\bmod n$ gives the finite rotation. Conversely, $x_{i+j}=u_i$ recovers the source word. [TripleExact](TripleExact.lean) proves the equivalence for any positive length. The maximum is asserted only for the stated family.

## Where to check the proof

The [twelve contracts](theorem-contracts.json) use the declarations in the namespace `TriplePeriod`. Each row links to a proof source.

| Contract IDs | Argument |
| --- | --- |
| `rotations`, `original`, `rotation-iff` | [TripleExact](TripleExact.lean) joins both directions and changes the convention for rotations. |
| `period`, `difference`, `height` | [TripleBasics](TripleBasics.lean) proves the power identity for $D x(i)=x(i+3)+x(i)$, deduces $D^M=0$ and finds the last nonzero difference of a nonzero functional. |
| `phase-period`, `phase` | [TripleHead](TripleHead.lean) evaluates that difference at shifted unit vectors. For a nonzero functional vanishing on a covering subspace, the zeros form one class modulo three. |
| `same-phase`, `collision` | [TripleCollision](TripleCollision.lean) shows that equal heights have equal phases and distinct heights have distinct phases. Both checks must vanish on the same covering subspace. |
| `upper` | [TripleUpper](TripleUpper.lean) embeds the annihilator into the space of functions on the realized height and phase pairs. Their two projections are injective. |
| `witness` | [TripleAttain](TripleAttain.lean) proves coverage and surjectivity of the check map separately. Its kernel attains the bound. |

[TriplePeriod](TriplePeriod.lean) defines the model. [Model.lean.in](audit/Model.lean.in) checks the difference operator, shifted unit vector, period, annihilator and head condition against their meanings. It also compares four internal theorem types with independently written propositions. These concern the simultaneous shift, a nonzero test on a unit vector, coverage of the kernel and surjectivity. The construction starts with $f(x)=x_0+x_M$, takes its last nonzero difference of order $r$, and uses the last $m=\min(M,3)$ levels from $r+1-m$ through $r$ at shifts $0,M,\ldots,(m-1)M$. The public witness statement is existential.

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

Only `--output` runs the full proof. The [source inventory](sources.json) fixes the inputs, direct imports and order. The driver builds all seven local objects from source in a new directory. It trusts the installed compiler and cached upstream libraries at the stated revisions. The import probe and the [word examples](../verification/README.md) have narrower scope.

The shared referee checks the raw types and the linked statement sheet, and reports axioms for the compiled declarations. The local audit compares the twelve types in the kernel, demands rejection of each [named change](alterations.json), and checks the [literal client](audit/ClientExact.lean.in) and [five wrong uses](audit/WrongExact.lean.in). The last file must fail with the [specified diagnostics](audit/rejections.txt). A different type alone need not express a false proposition.

[Inventory.lean.in](audit/Inventory.lean.in) walks the imported declarations. [The reader](evidence.py) reconciles module owners, declaration counts and library dependencies, checks proof-body paths from the finite theorem to both arguments, and compares the axiom sets with the referee. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Inspect `receipt.json` alongside `build.jsonl`, `objects.json`, `tests.jsonl`, `referee.log` and `checks/` in the new proof directory. The receipt covers that run and its inputs. Release and archive authentication are separate.

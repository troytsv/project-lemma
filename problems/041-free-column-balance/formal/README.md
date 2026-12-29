# Replaying the free-column proof

Start with the first seven propositions in [Statement.lean](../Statement.lean). The main upper bound is [`FreeBalance.Binary.full_matrix`](FBResult.lean). The sharp examples use the *same* matrix predicate in [`FreeBalance.Binary.sharp_cost`](FBSharp.lean). For the nine-column example, [`TestGraph.Bip.six_gap`](TBSharp.lean) states existence at six, failure of balance for **every** suite of six and balanced existence at seven.

A suite has indexed rows, which may repeat. A pair on distinct columns must occur exactly when its two values extend to some legal full row. The rule on the constrained columns is arbitrary. It must leave the designated free bits independently assignable. Observing all four interactions of a bit with each other bit does not by itself establish freedom under higher-order rules. See the [small checks](../verification/README.md).

## Running the verifier

Use the source archive or the tree at `free-column-balance-v1.0.0`. Keep the path from the repository root through `problems/041-free-column-balance` and the shared publication tools. In the repository root, run `sha256sum -c problems/041-free-column-balance/MANIFEST.sha256` to check the [companion manifest](../MANIFEST.sha256). The paper and the hosted checks have separate release checks.

Use Python 3.11 or later with assertions enabled and [Lean 4.36.0](lean-toolchain) at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [Lake manifest](lake-manifest.json) pins nine packages including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep the directory names short and avoid path-list separators.

In a POSIX shell, start at the repository root. The cache request lists the ten direct Mathlib imports, including `Mathlib.Combinatorics.Hall.Finite`. It retrieves their dependencies as well.

~~~sh
set -eu
cd problems/041-free-column-balance/formal
work=$(mktemp -d)
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 -u replay.py --output "$work/proof"
~~~

For a previously populated cache you can run offline from `formal/`. Give the absolute Lean executable and the directory of the nine detached package checkouts. Substitute your own paths below. On Windows use `py -3` in place of `python3`.

~~~sh
python3 -I -B replay.py --lean /path/to/lean --packages /path/to/packages --preflight
python3 -I -B replay.py --lean /path/to/lean --packages /path/to/packages --probe /new/path/imports
python3 -I -B -u replay.py --lean /path/to/lean --packages /path/to/packages --output /new/path/proof
~~~

Each probe or output directory must be new and outside both the problem and the packages. The probe loads the upstream imports together with an empty project object directory. It also runs both Python example checks. Only `--output` compiles the full project. It builds one module at a time with warnings treated as errors, starting from empty output and ignoring ambient Lean import paths. The last line gives `PASS free-column replay`, the SHA-256 of `receipt.json` and elapsed seconds. Source and contract checks are portable. Object hashes, elapsed times and absolute command paths can depend on the machine.

## From the article to the theorem names

The identifiers below select entries in [theorem-contracts.json](theorem-contracts.json) and [Statement.lean](../Statement.lean). The [binding table](bindings.json) names the original theorem for each entry. The paper writes each rounding step as a floor. In Lean division of natural numbers rounds down, and $b-a-1$ truncates at zero.

| Paper location | Contract identifiers | Meaning and proof sources |
| --- | --- | --- |
| §1, upper bound | `full-matrix`, `matrix`, `upgrade` | [FBResult](FBResult.lean) applies [FBUpgrade](FBUpgrade.lean) at the precise types required by [FMIndexed](FMIndexed.lean). The final result has no support-law hypothesis. |
| §1, attainment | `sharp-cost`, `encoded`, `decoded`, `decoded-balance` | [FBSharp](FBSharp.lean) identifies the free bit of the graph with the sole free coordinate of the matrix. The lower bound asks only for balance. |
| §2, first discrepancy | `six`, `six-gap`, `two-each`, `small-balanced` | [TBSharp](TBSharp.lean) and [FBResult](FBResult.lean). Through five rows the hypothesis is a partner displaying all four assignments for each free bit. A reduced instance with at least two parameters supplies one by freedom and the partner's two possible values. |
| §3, graph model | `apart`, `common-center`, `extendible-iff`, `free-iff`, `reduced` | [TGSpec](TGSpec.lean), [TGGeometry](TGGeometry.lean) and [TGPatterns](TGPatterns.lean). For distinct columns only two disjoint edges both set to one are forbidden. |
| §3, deletion theorem | `row-tags`, `lower`, `upper`, `build-injective`, `build-size`, `build-balanced`, `ordinary-iff`, `balanced-iff` | [TGLower](TGLower.lean) and [TGUpper](TGUpper.lean) give the two directions. [TGCost](TGCost.lean) compares feasibility at $|V|+b$ to deletion of at most $b$ vertices, for every $b\ge0$. The lower map also proves that every suite needs at least $|V|$ rows. |
| §3, complete bipartite graphs | `good`, `deletion-lower`, `deletion-upper`, `minima`, `sizes`, `sharp` | [TBGraph](TBGraph.lean), [TBMin](TBMin.lean) and [TBSharp](TBSharp.lean). Use $2\le a\le b$ and $a+b\ge5$. For $N=6$ use $a=2$. For $N\ge7$ use $a=\lfloor(N-1)/3\rfloor$. |
| §4, sets through a specified point | `level`, `growth`, `next-level`, `extend-small` | [Chains](FBChains.lean), [shadow count](FBShadow.lean), [Hall step](FBHall.lean) and [extension](FBSmall.lean). The point lemma assumes $t\ge1$, $3t+2\le N$, $t+2\le q$ and $t+q<N$. |
| §5, all supports together | `reserve`, `orient`, `fill`, `four`, `parts-distinct`, `assemble` | [FBSpec](FBSpec.lean) defines the sides of each support. [FBOrient](FBOrient.lean), [FBSeparate](FBSeparate.lean) and [FBParts](FBParts.lean) control the common copy set, distinctness and interactions. |
| §5, return to rows | `prepare`, `legal-and-complete`, `index-rows`, `standard-balanced` | [FMInput](FMInput.lean) forms classes from observed values. [FMRows](FMRows.lean) keeps each old constrained tuple once plus one extra for each chosen index. [FMIndexed](FMIndexed.lean) puts the common one at index zero. |

## Reading the evidence

The [driver](replay.py) first checks the [input digests](proof-map.json) and [module inventory](sources.json). Every proof source is in the import closure of [Paper041](Paper041.lean). The shared referee checks closed propositions. To use it, this file specializes the universe levels of 35 original theorems to zero. The other nine use their original names directly. The specializations impose no extra mathematical hypotheses. The [independent universe checks](checks/joint/Levels.lean.in) restore each separate level and check the full original type of **all 44** theorems by kernel comparison and direct application.

A full replay saves the following evidence.

- `build.jsonl`, `objects.json` and the compiler logs give the source, parent objects, commands and output digests for the 24 modules.
- `referee.log` records the direct contracts, the shared module audit and the comparison against the linked statement sheet. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [Inventory](checks/joint/Inventory.lean.in) traverses all 328 project declarations, including 248 theorems. It records dependencies in statements and proof bodies separately and checks the axiom dependencies of 502 directly referenced library declarations. [evidence.py](evidence.py) checks that every declaration is accounted for and that the proof paths supporting the result are present.
- [Changed](checks/joint/Changed.lean.in) must reject one altered type for each contract. A rejected type establishes a difference from the actual declaration. It does not decide whether the alternate proposition is true. [Literal](checks/joint/Literal.lean.in) elaborates 52 additional examples using the underlying coordinates, sets, counts and tests.
- `tests.jsonl` and `receipt.json` link those checks to the same objects. The two Python example checks are independent of the proof terms. No answer from either script enters a theorem as a hypothesis.

The public commands use Mathlib's own Hall module. The offline author check used a partial cache, with that same upstream module supplied separately at its pinned revision. The optional programmatic supplement checks its five object digests and is disabled on hosted runs.

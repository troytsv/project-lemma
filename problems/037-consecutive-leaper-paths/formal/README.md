# Longest leaper walks on thin rectangular boards

A move changes the two coordinates by $r$ and $r+1$ in either order, with
either sign on each coordinate. Start with [the statements](../Statement.lean#L370)
and the [coordinate model](Absolute.lean#L16). A path visits distinct
squares and has free endpoints. A cycle has at least three visits, with
one more legal move from the last visit to the first. Its starting square
is counted once.

## Reading the table

Take $r\ge3$, $h=3r+1$, $n\ge h$, $D=n-h$ and $B=2(r+1)n$.
The entries count squares visited on an $h$ by $n$ board.

| Condition | Longest path | Longest cycle |
| --- | ---: | ---: |
| $D=0$, odd $r$ | $B-r+1$ | $B-r-1$ |
| $D=0$, even $r$ | $B-2r+1$ | $B-2r-2$ |
| $D=1$ | $B-1$ | $B-2$ |
| $D=2$, $r\in\{3,4,5,6,8,10\}$ | $B$ | $B-2$ |
| $D=2$, all other $r$ | $B-1$ | $B-2$ |
| $D\ge3$ | $B$ | $B-2$ |

[Expected.lean](Expected.lean#L10) states both optima using only the
absolute-coordinate model. [`Compare.all`](CompareAll.lean#L21) proves
the independent table. [`Thin.uniform`](Uniform.lean#L38) proves both
maxima also on the transposed board. A maximum comprises attainment
and an upper bound on every legal list.

- **Two extra columns.** On $22$ by $24$ with $r=7$, the path maximum is
  $383$, one below $B$. On $25$ by $27$ with $r=8$ it is $486=B$.
  See the [necessity](ShortUpper.lean#L43), the [six constructions](FirstWidth.lean#L16)
  and the [two instances](CheckBoard.lean).
- **A specified jump.** Rows and columns start at zero. A path of $B$
  visits makes exactly one move between squares in rows $r$ through $2r$.
  [Rigidity](Rigidity.lean#L48) and [the split lengths](Balance.lean#L78)
  give this necessity and the departure visit. If the departing square
  is $(i,j)$ and $M=(r+1)n$, the **one-based** departure number is
  $2\lceil M/2\rceil$ when $i+j+r$ is even, and $2\lfloor M/2\rfloor$
  otherwise. For $D\ge3$, [`Thin.rectangle_positions`](Rectangle.lean#L42)
  also proves sufficiency for every legal ordered pair in these rows.
  On $13$ by $19$, $(4,0)$ to $(8,5)$ departs at visit $96$ and the
  reversed jump at $94$. The [same forward jump on 13 by 15](Adverse.lean#L11)
  cannot be prescribed even though the maximum $150$ is attainable.
- **Starting colour.** For the $h$ by $n$ orientation, specifying the
  parity of row plus column costs one visit exactly for colour zero on
  an even-$r$ square. See [`Thin.starting_color`](Starting.lean#L89).
  Specifying a square is stronger. On $13$ by $13$, a longest path can
  start on colour one, yet cannot start at $(4,1)$.
- **Many sets.** On each square [`Thin.many_squares`](Families.lean#L89)
  gives at least $2^{r^2}$ distinct visited sets for each of the path
  and cycle optima. The paths can share the ordered endpoints in
  [`squareChoice`](FullSpec.lean#L51). Distinctness is on the labelled
  board, before any identification by symmetry.
- **Limit.** When $r$ tends to infinity and $n\ge3r+1$ eventually, the
  visited fraction tends to $2/3$, even when one chooses between the
  two maxima at successive terms. See [`Thin.pairwise_density`](Joint.lean#L35).

## Replay

Keep the repository layout, including the [licence](../../../LICENSE),
the four [shared checks](../../../tools/skills/project-lemma-publication/scripts)
listed in [proof-map.json](proof-map.json) and the local [.gitattributes](.gitattributes).
The latter preserves three files whose line endings enter the hashes.
Use a clean copy and run the following commands **from this directory**
with Python 3.10 or newer, assertions enabled. Use an unoccupied output
directory for each run.

### Source and board checks

No Lean installation is needed for these two commands.

```sh
python3 -I -B -X utf8 replay.py --sources
python3 -I -B -X utf8 replay.py --examples ../board-readback
```

On Windows replace `python3` with `py -3`. Source mode checks bytes,
imports, the generated statement sheet and the changed-type program.
Example mode also checks the actual visits. It reconstructs 14 source
files from witnesses and tests their correspondence with the supplied
Lean inputs. For example, [the rings](seams.py) can pass individually
yet share a square, and [a change of starting square](corners.py) can
preserve every jump but repeat an interior visit. The two checks include
valid neighbours. These finite tests complement the universal proofs.

### Full proof with cached dependencies

Use Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and the nine detached package revisions in [lake-manifest.json](lake-manifest.json).
Use the actual Lean executable and the directory containing package
checkouts with built libraries. The helper does not fetch dependencies.

```sh
python3 -I -B -X utf8 replay.py --lean /path/to/bin/lean --packages /path/to/packages --preflight
python3 -I -B -X utf8 -u replay.py --lean /path/to/bin/lean --packages /path/to/packages --output ../proof
```

In PowerShell, for example,

```powershell
py -3 -I -B -X utf8 replay.py --lean C:\Lean\bin\lean.exe --packages C:\Lean\packages --preflight
if ($LASTEXITCODE -ne 0) { throw 'Preflight failed' }
py -3 -I -B -X utf8 -u replay.py --lean C:\Lean\bin\lean.exe --packages C:\Lean\packages --output ..\proof
```

### Preparing a library cache

If the dependencies are missing, Lake can fetch them from their
upstreams. This optional step needs network access. Use the pinned
toolchain and keep the manifest unchanged. For a Bash shell,

```bash
set -euo pipefail
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
read -ra libs <<< "$targets"
lake exe cache get "${libs[@]}"
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 -u replay.py --output ../proof
```

For PowerShell,

```powershell
$list = py -3 -I -B -X utf8 replay.py --cache-modules
if ($LASTEXITCODE -ne 0) { throw 'Input check failed' }
$targets = $list -split ' '
lake exe cache get @targets
if ($LASTEXITCODE -ne 0) { throw 'Library cache failed' }
lake env py -3 -I -B -X utf8 replay.py --preflight
if ($LASTEXITCODE -ne 0) { throw 'Preflight failed' }
lake env py -3 -I -B -X utf8 -u replay.py --output ..\proof
```

The list comprises nine direct mathlib imports. `Init` belongs to Lean.
The replay checks the compiler version and revision, the package HEADs,
the availability of imports and the absence of local module names in
upstream directories. It trusts the installed Lean distribution and
upstream library builds. Its proof search path uses the new output first
and the specified libraries. The old package name in [lakefile.toml](lakefile.toml)
comes from the predecessor toolchain setup. All proof compilation is
performed by [replay.py](replay.py).

## What a successful full replay establishes

1. It runs the 15 board checks and builds the 215 proof modules and 13
   specification or comparison modules one at a time into an empty
   directory. The `original/` files supply input data and importable
   witness generators. Their historical command-line demonstrations
   are outside the replay. Use `--examples` for the supported entry point.
2. [Statement.lean](../Statement.lean) elaborates separately. Each of
   the [80 exact propositions](theorem-contracts.json) is checked both
   against its kernel theorem and through the sheet. Seventeen top-level
   proposition names in [the input specification](specification.json)
   have their bodies written out on the sheet. The check uses definitional
   equality. All 8,706 local kernel declarations undergo the axiom audit,
   including private declarations. Allowed axioms are `propext`,
   `Classical.choice` and `Quot.sound`.
3. [The kernel query](Query.lean.in) reports the 80 theorem types, 50
   definitions and local references in types and values. [The route
   check](routes.py) reconstructs each closure and tests the
   [44 selected paths](paths.json). The union has 7,840 local declarations.
4. [One change per proposition](alterations.json) must fail at the exact
   named comparison. A timeout, missing import or unrelated type error
   fails the replay. Rejection records a different type. It does not
   establish that the changed assertion is mathematically false.

Look for `PASS fresh leaper proof and checks` and a new `verified.json`.
Inspect `referee.log`, `query.log`, `wrong.log` and the `example-*.log`
files for the underlying reports.

## Credit

Project Lemma's *Longest Zebra Paths on Seven and Eight Rows* supplies
two definitions and two proofs. [Path.lean](Path.lean#L10) retains
`Zebra.Cell` and `Zebra.IsPath` from the
[earlier path model](https://github.com/troytsv/project-lemma/blob/seven-eight-zebra-paths-v1.0.3/problems/025-seven-eight-zebra-paths/formal/Path.lean).
[Mixed.lean](Mixed.lean#L12) reuses the proofs of `Zebra.pair_cover` and
[`Zebra.mixed_cover`](Mixed.lean#L48) from the
[earlier cover argument](https://github.com/troytsv/project-lemma/blob/seven-eight-zebra-paths-v1.0.3/problems/025-seven-eight-zebra-paths/formal/Mixed.lean)
with a new module header. The [general leaper relation](Path.lean#L27)
and the [independent absolute-difference model](Absolute.lean#L16)
are supplied here. The repository's [MIT licence](../../../LICENSE)
applies to the proof package. The listed Lean and mathlib dependencies
retain their own licences.

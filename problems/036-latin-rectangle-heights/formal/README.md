# Checking the Latin rectangle bounds

Number rows, columns and symbols from zero. Let $L_i(j)$ be the
symbol in row $i$, column $j$. Each row is a
permutation and no column repeats a symbol. The position of $x$ in row
$i$ is $p_i(x)=L_i^{-1}(x)$. The imbalance of a $k$ by $n$ rectangle is

$$
 I(L)=\sum_{x<y}\left|\sum_{i=0}^{k-1} |p_i(x)-p_i(y)|-\frac{k(n+1)}3\right|.
$$

Write $A(k,n)$ for its minimum and $t=6/\pi^2$. Start with the
[statement on displayed entries](../Statement.lean#L597). The lower
bound holds for every admissible rectangle. At the same dimensions a Latin
rectangle attaining the minimum satisfies the upper estimate. The [position model](LatinSpec.lean#L7) uses the equivalent
injectivity condition proved in [EntryCubic](EntryCubic.lean#L16).

## Which range applies?

Fix $0<a<t$ and put $n_0=\max(9,\lceil3/a\rceil)$.

| Hypotheses | Lower bound for $A(k,n)$ | Upper bound | Lean proof |
| --- | --- | --- | --- |
| $n\ge n_0$, $2\le k\le an$ | $(t-a)n^3/12$ | $2^{54}n^3$ | [Uniform constants](Cubic.lean#L21) |
| $n\ge\max(n_0,\lceil2/(t-a)\rceil)$, $2\le k\le\lceil an\rceil$ | $(t-a)n^3/24$ | $2^{54}n^3$ | [Both roundings](Roundings.lean#L11) |
| $n\ge24$, $k=\lfloor tn\rfloor$ | $n^2/96$ | $2^{54}n^3$ | [Critical floor](FloorEdge.lean#L9) |

The first two rows give cubic order. At the critical floor the exponents
differ. The proof leaves the order at this endpoint open and gives
no running-time bound for finding a minimizing rectangle.

For a short check of the constants, the [finite lower bound](FirstRow.lean#L65)
for $k>0$ and $n\ge2$ gives

$$
 I(L)\ \ge\ \frac{n^3}{12}(t-k/n)+\frac{n(k-3)}{24}.
$$

[Recenter](Proportions.lean#L11) at $a$. The excess over
$(t-a)n^3/12$ in the right side is
$n((2n-1)(an-k)+an-3)/24$, nonnegative in the first row.
In the second row the width condition gives $an+1\le(a+t)n/2$.
Use the first estimate with $(a+t)/2$. For the critical floor use
[the correction term](Proportions.lean#L29). On the upper side the
[construction](Broad.lean#L41) costs at most $2^{46}q^4 n^3$ for
integers $k,q\ge2$ satisfying $qk\le(q-1)(n-1)$. The
[choice of four](WindowBounds.lean#L12) works throughout the table.
[Finite minimization](WindowBounds.lean#L29) then gives the attaining witness.

## Comparing different widths

For $k\ge2$ write $U(k,n)$ for the minimum when each row is still
a permutation and a column may repeat symbols. Define

$$
 L_k=\inf_{N\ge1}\left(\frac{U(k,N)}{N^3}+\frac{k}{N}\right).
$$

The [infimum theorem](LimitConstant.lean#L83) permits any positive
old width $N$, even $N<k$. The column restriction applies at the **new**
width $n\ge k$. For these widths the [joint estimate](LimitTracks.lean#L35)
is

$$
 L_k-\frac{k}{n}\le\frac{U(k,n)}{n^3}\le\frac{A(k,n)}{n^3}
 \le L_k+\frac{k}{2\sqrt n}+\frac{2k(k+1)}{n}.
$$

The [finite comparison](LimitReal.lean#L49) gives an upper bound for
$A(k,n)/n^3$ using any list of old rows in place of a minimizing list. Its correction
is $k/N$. For example, the old rows 01 and 10 have zero score, yet
$L_2>0$. Swapping $N$ for $n$ also fails. The [width test](LimitControl.lean)
takes $k=2$, $N=3$ and every $n\ge4\,000\,000$.

At [fixed height](MedianLimit.lean#L80) the normalized Latin minimum
converges to $L_k$, with $1/12\le L_k\le38$. One can check the
[entire assertion on entries](../Statement.lean#L917) at once.
The [joint estimate](LimitTracks.lean#L35) gives the same limit for
unrestricted rows by squeezing.

Here is the link to the earlier median bound. In the first row give
the left half of the symbols weight $+1$, the right half $-1$ and a
middle symbol weight zero. The [squared prefix sums](MedianCuts.lean)
in that row and nonnegative cut energies in the other rows give
[the finite inequality](MedianLimit.lean#L25)
$12 I(L)\ge n^3-n-2kn(n+1)$. For $n\ge k\ge2$ the correction
$12kn^2$ covers $n+2kn(n+1)$. Apply the inequality to a Latin
minimizer and take the infimum of $A(k,n)/n^3+k/n$ over $n\ge k$.
The [two infimum formulas](LimitConstant.lean#L83) give the same
number. Hence $1/12$ also bounds the [corrected score of any
list of rows](MedianLimit.lean#L74) from below, even when $N<k$.

For [varying height](LimitTracks.lean#L68), take integer $k=k(n)$
with $2\le k(n)\le n$ eventually and $k(n)/\sqrt n\to0$.
Subtract $L_{k(n)}$ from each normalized minimum. Both differences
tend to zero. This leaves open the behavior of $L_{k(n)}$ itself.
At height comparable to $\sqrt n$ the upper error need no longer
vanish.

## The simultaneous assignment

The [assignment theorem](StripWitness.lean#L9) chooses a single
threshold per row before coloring. The [expanded statement](../Statement.lean#L933)
displays both counts, the movement bound and the signed sum over ordered
pairs, including the diagonal, with the signs evaluated in the original
order. The input rows satisfy the [window bound](Sparse.lean#L9).
The [ordinary choice of bins](Strip.lean#L21) is allowed for $4w\le n$,
where $w=2^{18}q^2s$. This theorem applies for $s>0$, $n\le s^2$,
$q,k\ge2$ and $qk\le(q-1)(n-1)$.

For a test of the window hypothesis let $q=2$, $s=2^{24}+1$,
$n=s(s-1)=16w$, $k=4w$. If every row is the identity, symbol zero
starts in column zero every time. Only the first two bin centers
are within $2w$ of zero. Together they can hold $2w$ copies, too few.
With $p_i(x)=(x+4i)\bmod n$ instead, each symbol runs through a full
residue class modulo four. Every window of length $r$ contains at
most $r/4+1$ occurrences. Keeping each position in its original bin
gives at most $w/4$ copies of any symbol there. The signed cost is at
most $kn^2w/2$, which fits the stated bound.

## Quick checks on actual entries

Take $L_i(j)=2(j+i)\bmod 7$ for $0\le i<3$.
The rows are

    0 2 4 6 1 3 5
    2 4 6 1 3 5 0
    4 6 1 3 5 0 2

The centre is 8. The position of $x$ is $(4x-i)\bmod 7$.
The six contributions grouped by first-row separation are
$20,11,7,9,5,0$, giving 52. Using the entries directly as positions
gives 44. See [the proof](Boundary.lean#L25) and
[the independent calculation](wide_test.py#L43).

At width 21 with $a=1/2$, the cyclic shifts $L_i(j)=(j+i)\bmod21$
give scores $18068/3$ at height 10 and $19400/3$ at height 11.
Both lie in the rounded range. At width 24 with $a=3/5$, the two
roundings 14 and 15 straddle $24t$. Here the second row of the table
does not apply. The finite lower expression is negative at 15 even
though the cyclic rectangle scores 12760. The
[checked bounds for $\pi$](AngleControl.lean#L10) suffice for these
range checks. None of these sample scores is claimed minimal.

For $k=3$ and $N=1$ the only old rows are 0, 0, 0. Their score
is zero. Two distinct new symbols always choose the same old label.
Their old distance is zero, giving absolute deviation 2 from the
target. For $n=4$ the twelve ordered pairs therefore contribute 24.
[Three-row sampling](three.py) also checks why the last singleton
bin must be merged in this case.

With three rows of width four, compare

    0123    0123
    0312    3012
    2031    2301

The first list repeats 0 in its first column. Its six signed deviations
in pair order 01, 02, 03, 12, 13, 23 are $(0,1,0,0,-1,0)$.
The second list is Latin, with deviations $(-2,1,0,0,1,0)$.
The scores 2 and 4 attain the respective minima. The
[fixed-first-row calculation](column_control.py) and an independent
[count of all 13,824 labeled triples](three_four.py) check this
finite example in Python.

## Replay from this directory

The surrounding tree can move as a unit. Keep the problem directory
under `problems/`, its original name, the top-level license and the
[shared checker](../../../tools/skills/project-lemma-publication/scripts/referee_replay.py).
The statement heading depends on the directory prefix.
Use a short local path on Windows. Use Python 3.10 or later with assertions
enabled, Git, and the Lean 4.36.0 toolchain with Lake. Lake obtains upstream
dependencies on the first run. Only library objects are
reused. Choose a new output directory outside this directory.

On Linux, run

~~~sh
set -eu
python3 -I -B -X utf8 replay.py --sources
targets=$(python3 -I -B -X utf8 replay.py --cache-modules)
lake exe cache get $targets
lake env python3 -I -B -X utf8 -u replay.py --output ../replay
~~~

On Windows, run in PowerShell

~~~powershell
py -3 -I -B -X utf8 replay.py --sources
if ($LASTEXITCODE -ne 0) { throw 'Source verification failed' }
$list = py -3 -I -B -X utf8 replay.py --cache-modules
if ($LASTEXITCODE -ne 0) { throw 'Cache target check failed' }
$targets = $list -split ' '
lake exe cache get @targets
if ($LASTEXITCODE -ne 0) { throw 'Library cache failed' }
lake env py -3 -I -B -X utf8 -u replay.py --output ../replay
if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
~~~

With existing upstream libraries, omit the cache command and call the
driver directly. Supply the executable and package directory appropriate
to the machine. For a nonstandard Elan home, provide the actual
compiler executable. Use ordinary detached checkouts with a local
`.git/HEAD` file. Avoid the path-list separator in directory names
(`:` on Linux or `;` on Windows).

~~~sh
python3 -I -B -X utf8 -u replay.py --lean /path/to/lean --packages /path/to/packages --output ../replay
~~~

Use `--preflight` in place of `--output ../replay` for checks up through
library availability. The [manifest](lake-manifest.json) fixes nine
detached checkouts, including mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The cache targets are
the 29 direct mathlib imports. The driver checks compiler revision
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, the nine revisions and
availability of direct imports. It trusts the installed toolchain and
upstream builds. Its import path consists of the new output and those
libraries. It never requests a package update.

## What a successful run establishes

1. [The driver](replay.py) verifies the [source inventory](proof-map.json)
   and the generated [statement sheet](../Statement.lean). It compiles
   all 106 proof modules in dependency order with one Lean thread,
   `-DElab.async=false` and warnings as errors. The Lean memory setting
   is `-M3550` on Windows and `-M6144` on Linux. The audit adds
   `-DmaxHeartbeats=1000000 -DmaxRecDepth=18000 -s32768`.
2. The independent [137 contracts](theorem-contracts.json) are checked
   against the compiled declarations and again through the statement
   sheet. The [referee audit](../../../tools/skills/project-lemma-publication/scripts/referee.py)
   covers all 1,274 local kernel declarations, including private ones.
   Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
3. The [main traversal](RouteCheck.lean.in), [growth traversal](TrackRoutes.lean.in)
   and [median and assignment traversal](MedianRoutes.lean.in) follow
   constants in types and values. Their 12, four and seven roots reach
   828, 234 and 703 local declarations respectively, with 882 distinct
   declarations overall. The [required paths](paths.json) give direct
   steps, exclusions and complete graph digests. The
   [countertests](controls.py) remove direct links, including cases
   that preserve all 12 counts in the first traversal.
4. The [main](alterations.json), [growth](track-edits.json),
   [median](median-edits.json) and [assignment](assignment-edits.json)
   tests cover all 137 claims. Their schedules
   ([main](checks.json), [growth](track-checks.json),
   [median](median-checks.json), [assignment](assignment-checks.json))
   split 304 alterations into 256 full type comparisons, 39 applications
   to changed types and nine checks using only controlled unfolding.
   Each application must give the predicted mismatch at the right
   source location. The 25 corresponding unchanged applications must
   work. The tests using controlled unfolding expand selected definitions
   and use reducible transparency. They require 58 matches and 172
   mismatches, including all 39 application tests, the nine remaining
   cases and 124 full comparisons. A mismatch concerns the type.
   The altered assertion may still be true. For example, changing the
   tie sign reverses every summand on the diagonal together and leaves
   the absolute value unchanged. A timeout, parse failure, missing
   diagnostic or unrelated error fails the run.
5. Nine Python programs check concrete rows, scores and sampling.
   They include both three-by-four counts above, [two-row sampling](two.py),
   [three-row sampling](three.py), [small shifts](literal.py),
   [the construction](wide_test.py), [lower-bound controls](physical.py),
   [median examples](median_rows.py) and [bin controls](bin_rows.py).
   Equal scores can occur with different column behavior, as with
   01, 01 and 01, 10.

Inspect `referee.log`, `route.log`, `tracks.log` and `bridges.log` in
the output directory. Negative tests give `edits.log`, `apply.log` and
`shapes.log` there and in `growth/`, `median/` and `assignment/`.
The intermediate series has a separate `extension/shapes.log`.
The 106 module logs, 18 check logs and nine example logs must have
133 distinct relative paths even on a case-insensitive file system. In particular,
`Physical.log` records compilation and `example-physical.log` reports
scores. The script writes `verified.json` after the final source
and object checks. Retain the command output as well as the receipt.

## Attribution and exact sources

[FiniteHall.lean](FiniteHall.lean) is the finite-index Hall theorem of
Alena Gusakov, Bhavik Mehta and Kyle Miller, reproduced from
`Mathlib/Combinatorics/Hall/Finite.lean` at the pinned revision under
[Apache 2.0](LICENSE). Its header is retained. The repository
[license](../../../LICENSE) applies to the project work. The definitions
in [LatinSpec.lean](LatinSpec.lean) use the Li–Ganesh score as in Project
Lemma's earlier Latin rectangle imbalance paper (010).
[MedianCuts](MedianCuts.lean) adapts its median weights from the
rationals to the reals. [MedianLimit](MedianLimit.lean) recovers its
finite estimate using the common signed inequality and cut identity.
The source is [010, version 1.0.4](https://github.com/troytsv/project-lemma/tree/4335551267d61f05e3c73b91538c36c67274ab4f/problems/010-latin-rectangle-imbalance/formal).

The other lower estimate combines its signed inequality with the extremal direction
used by [Haobo Ma and Wenlin Zhang](https://doi.org/10.5281/zenodo.24637833)
in studying zero imbalance. [The row estimates](FirstRow.lean#L22)
are proved directly here. The finite cosine estimate is stated for Latin rectangles.
The [corrected lower bound](LimitTracks.lean#L13) for arbitrary rows
follows separately from the infimum.

[Li and Ganesh, Proposition 10](https://arxiv.org/pdf/2611.06003v1#page=12)
proved convergence for two rows and gave a permuton formula.
[Borga and Lin, Propositions 2.6–2.7](https://arxiv.org/pdf/2412.19730v3#page=18)
use ranks of sampled points to approximate high-dimensional permutons.
The finite comparison here accounts for ties in the draws and for the
cost of enforcing the Latin condition at the target width.

No earlier proof objects are required. Retain [.gitattributes](.gitattributes)
and the supplied line endings when copying this directory.

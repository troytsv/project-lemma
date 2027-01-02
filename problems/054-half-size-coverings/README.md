# Half-size coverings with cubic excess

**054 · [Article](https://troytsv.github.io/project-lemma/papers/054/) · [Paper](paper/paper.pdf) · [Verification](PUBLICATION.md) · [Citation](CITATION.cff)**

How many lists of 2,048 people ensure that every group of 13 among 4,096 people appears together on some list? **18,174 lists suffice.** The corresponding construction in [Morello, Theorem 12](https://hexagonmath.org/pdf/2612.09545v1) gives 22,470. At least 16,402 are necessary. The [worked example](GUIDE.md) explains how to build the lists and where the gap remains.

## How does the extra cost grow?

Fix an integer $g\ge 3$. On $g2^m$ points let each block contain half the points and require every $t=m+g-1$ points to lie together in a block. Morello asked about the excess above $2^{m+g}$. [Theorem 1](paper/paper.pdf#page=1) bounds it by a cubic in $m$. The construction assigns different slopes to groups of points. Only quadratically many of the resulting equations give blocks that are too large.

[Theorem 2](paper/paper.pdf#page=1) explains when the cubic cost is unavoidable. Give each point a binary vector of length $t$. Allow up to $2^{\lfloor t/64\rfloor}$ blocks to be arbitrary. Every other block must consist of all points satisfying one affine hyperplane equation on these vectors. Within this class the minimum excess has cubic order for fixed $g$. The bounds also track the dependence on the group count. If $r=\lfloor t/64\rfloor\ge\max(2g,g+40)$, the excess in this class has order $(2^{g-1}/g)t^3$ with absolute constants. The best unrestricted order remains open.

## Replay the finite proofs

Start in `problems/054-half-size-coverings/formal/` in a full checkout or the unpacked release. Use Bash, Python 3.11 or later, Git and Elan with the pinned Lean 4.36.0 toolchain. The first run needs network access for the libraries. Keep the checked sources in place and use fresh output directories.

```bash
set -euo pipefail
work=$(mktemp -d)
python3 -I -B -X utf8 replay.py --sources
python3 -I -B -X utf8 replay.py --cache-modules > "$work/cache-modules.txt"
read -ra imports < "$work/cache-modules.txt"
lake exe cache get "${imports[@]}"
lake env python3 -I -B -X utf8 replay.py --preflight
lake env python3 -I -B -X utf8 replay.py --probe "$work/imports"
lake env python3 -I -B -X utf8 replay.py --output "$work/proof"
```

Check for `PASS 054` and keep `$work/proof/receipt.json`. The [proof map](formal/README.md) explains the statements, dependencies and controls. To generate just the lists without Lean, use the [example instructions](verification/README.md).

[Earlier work](PRIORITY.md) · [Formal statements](Statement.lean) · [Replay the proof](formal/README.md) · [Generate the example](verification/README.md) · [Contributions](CREDITS.md) · [AI disclosure](../../AI_DISCLOSURE.md)

Preprint `half-size-coverings-v1.0.0` · 2 January 2027

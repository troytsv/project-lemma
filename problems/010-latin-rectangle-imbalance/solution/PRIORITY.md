# Priority review

Checked 2026-12-01 UTC. The finite claim is \(12I\ge n^3-n-2kn(n+1)\) for every \(k\times n\) Latin rectangle with \(k\ge1\). In particular, the limit inferior of the minimum imbalance divided by \(n^3\) is at least \(1/12\) at every fixed positive row count. This constant is a lower bound.

## Primary results and overlap

Mateo Díaz, Ronan Le Bras and Carla Gomes formulated the spatially balanced rectangle problem and derived the target mean distance \(k(n+1)/3\) in Proposition 1. Their article also gives structural obstructions to perfect balance and methods for finite optimization. [CPAIOR 2017 paper](https://www.cs.cornell.edu/gomes/pdf/2017_diaz_cpaior_balance.pdf)

Zhengyu Li and Vijay Ganesh prove cubic growth for each fixed row count. Their Theorem 5 and Remark 7 give optimized pigeonhole lower constants \(4/375\) for \(k=2\) and \(k/(12\cdot4^k)\) for \(k\ge3\). Their Proposition 6 gives an upper constant of order \(\sqrt{k}\). For two rows, Section 8 proves existence of the normalized limit and gives an upper bound of about \(0.1196\). The new estimate improves the cited pigeonhole lower constants and leaves the exact two-row limit open. [Li–Ganesh v1, Section 7](https://arxiv.org/html/2611.06003v1#S7) · [Two-row limit](https://arxiv.org/html/2611.06003v1#S8) · [Submission history](https://arxiv.org/abs/2611.06003)

TrureTuring's *Perfect Balance Forces the Latin-Rectangle Dimension Bound* proves the signed cut identity and applies it with linear weights in the first-row positions to prove \(n\le2k\) at zero imbalance. Its statement concerns exact balance. The present argument uses bounded median signs, evaluates their first-row energy, and bounds total row energy by the unordered-pair imbalance plus the diagonal term. The Lean identity proof was independently written. [Blueprint](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Latin/PerfectBalanceDimension.html) · [Pinned Lean source](https://github.com/the-omega-institute/trureturing/blob/687878cf845802aba2692eeb304cb960d1306431/D5/S3/Combinatorics/Latin/PerfectBalanceDimension.lean#L22-L75)

## Search coverage

Exact-title, arXiv-ID, quantitative-bound and cut-energy searches surfaced the TrureTuring dimension result. The Left to Solve query for the exact arXiv problem ID returned HTTP 404. Capped text queries returned unrelated visible results, and a GitHub search found zero open pull requests targeting the upstream main branch with `arxiv-2611.06003` in the title. These searches cover indexed results within those scopes. Priority for the finite bound and the uniform constant remains undetermined. [Left to Solve](https://lefttosolve.com/) · [GitHub search target](https://github.com/lefttosolve2/open-math-agents)

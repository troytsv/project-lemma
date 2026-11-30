# One-axis quota certificate pilot

The alternative emitter works on one already generated rooted branch. It preserves the branch's fixed physical base, exact conditional pool, and target. With an axis selected from the base, it keeps rows sharing more than one block with that axis in a separate dirty list. Their number in any solution is bounded by the axis's residual charge allowance. The remaining rows are colored as usual. If a clean exception is chosen, the child pool retains the declared color rows, surviving clean exceptions, and dirty rows, in that order.

The Python replay independently checks the axis choice and charge allowance, the exact live set, every numeric rejection, and the child's sparse candidate order. Hints use the existing one-byte rejection tape. The alternate archive uses an explicit quota-tree schema. It stays outside the canonical ordinary-color archives.

The first real pilot is case 10's branch rooted at 2433. It uses the quota rule at all three nodes and reduces numeric hint checks from 5,055 to 369. Its compact archive is 1,655 bytes and the small Lean module is 3,471 bytes. This result measures the conventional certificate workload.

From the workspace root:

```powershell
$script = 'project-lemma/problems/002-cover-40-12-2/checkpoint4/emit_quota_orbit_branch.py'
py -B $script --plan tmp/002-clean-orbits-all/case10/case10-clean-orbits.json --required 2433 --output tmp/002-quota-pilot2433 --native-row tmp/002-full-color-row-test32.dll --native-hints tmp/002-hint-choice.dll
```

The module imports `TwentySampleQuotaHints` and exposes `CoverForty.TwentySample.ColorTree.Layout10Quota2433.empty`. The pilot emitter writes a single Lean module when the branch needs at most 50,000 hints. Larger branches can produce a compact provisional archive but still need separate chunk emission before production use.

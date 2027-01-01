# Checking the selection and erasure theorems

The four entry points in [Statement.lean](../Statement.lean) share a proof graph. The theorem above each proposition appears in its source comment. [The inventory](theorem-contracts.json) gives all 53 exact types. In the statement sheet, replace hyphens in an ID with underscores and prefix it with `claim_`.

## Reading the result

A position $s$ works on $x$ if the word $i\mapsto x_{i+s}$ belongs to $U$. Equivalently there is **one** $u\in U$ with $x_i=u_{i-s}$ for every $i$. The finite set $S$ is chosen before both the erased set and the word. Fewer than $h$ erased positions may be anywhere among the $n$ positions. With each $x$ there must remain a working member of $S$. The injection in `hits` counts distinct positions, even if their images coincide.

* **`full-budget`** in [ShiftConclusion](ShiftConclusion.lean) requires all $n$ images of $U$ to be distinct, including the unselected ones. For $n=3\cdot 2^a$ and positive $c,h$, codimension $c$ with $|S|\le k$ is possible exactly when $c\le\min(2^a,3)$ and $h\cdot 3\cdot2^{c-1}\le\min(k,n)$. The unrestricted version is `budget`. The stronger uniform conclusion `simultaneous` chooses $U$ before $h,k$.
* **`physical`** in [ShiftResult](ShiftResult.lean) writes out the single-word condition, exact selection rule, minimum size and separation on general lengths. For $n=d m$ the constructed space works on $S$ exactly when $S$ contains an entire residue class modulo $d$. In this file and [ShiftSlices](ShiftSlices.lean) the number of classes is called $h$.
* **`tower`** in [ShiftResult](ShiftResult.lean) realizes all the indicated shorter dyadic lengths $m=3\cdot2^b$ at $c=2,3$ and $c-1\le b\le a$. The family behind it also gives $m=3$ at $c=1$, $m=3q$ at $c=2$ for $q\ge2$, and $m=3q$ at $c=3$ for $q\ge4$ divisible by four.
* **`parity-iff`** in [ShiftObstruction](ShiftObstruction.lean) applies to the displayed three-check kernel with length $6r$ and jump $d\equiv2\pmod 6$. Here $d$ denotes the jump. Coverage is equivalent to even $r$ and $6r\mid (2w+1)d$ for some natural $w$. At positive length the latter says the jump has odd order. This criterion concerns that kernel alone.

The other central contract, **`all-sets`** in [ShiftSurvival](ShiftSurvival.lean), supplies a single $U$ for every $S$ at a given admissible choice of parameters. The smallest number of hits as the word varies is the number of complete classes. Thus guaranteeing $h$ hits costs $hm$ for $0\le h\le d$ and is impossible above $d$. No classification of all other subspaces or lengths follows.

## Proof inventory

The first 41 propositions match the new theorem statements. Twelve more retain the original 048 types. The table gives the new contracts by source and logical role.

| Source | IDs | Check |
| --- | --- | --- |
| [ShiftLoads](ShiftLoads.lean) | hits, per-phase, total | Count distinct hits and force $h2^{c-1}$ positions in each phase modulo three. |
| [ShiftGuarantee](ShiftGuarantee.lean) | uniform, prefix, prefix-size, budget | Sum over the shorter length's fibres and use an initial segment of the required size. |
| [ShiftClasses](ShiftClasses.lean) | class-deletion, class-distinct, class-cost | Erase one position per complete class and minimize the size of a successful selection. |
| [ShiftSeed](ShiftSeed.lean) | Definitions used by the construction | `Essential` means coverage and a word with a unique hitting index. |
| [ShiftPair](ShiftPair.lean) | read-shift, pair-essential, pair-rank | Compare two coordinates, translate the comparison and recover the rank. |
| [ShiftParity](ShiftParity.lean) | jump, columns, period-six, read-three, three-cover | Choose an odd-order jump and evaluate all three checks on a shifted word. |
| [ShiftTriple](ShiftTriple.lean) | two-checks, triple-essential, triple-rank | Use a specified pulse to isolate a hit and to verify the dimension. |
| [ShiftObstruction](ShiftObstruction.lean) | parity-iff | Keep both necessity arguments and the positive direction. |
| [ShiftSlices](ShiftSlices.lean) | same-codim, chosen-hits, row-hit, row-test, row-cost, oriented, minimum-hits, realize | Prescribe the sole hit independently on each row. Match the universal lower bound on hits. |
| [ShiftResult](ShiftResult.lean) | one, two, three, plan, tower, physical | Construct each kernel, including the single comparison at length three. |
| [ShiftSurvival](ShiftSurvival.lean) | counted, upgrade, all-sets | Identify whole classes on the actual indices and deduce the simultaneous loss rule. |
| [ShiftConclusion](ShiftConclusion.lean) | simultaneous, full-budget | Combine the price obstruction with the separated construction. |

## What the checks distinguish

[The model check](audit/Model.lean.in) compares the local definitions with coordinate expressions, including the two maps, the interleaving, complete classes, the hit filter and both profiles. [The client](audit/ClientExact.lean.in) uses the forward shift convention and tests the two different spaces at length 48. [The physical examples](../verification/README.md) give words and fixed selections.

The driver [replay.py](replay.py) pins [the inputs](sources.json), checks the 19 local modules and 23 local import edges, and requests fresh objects from Lean 4.36.0. It checks the exact statement sheet and runs the shared referee. The separate kernel comparison expects a match for each original type and a mismatch for its [single named alteration](alterations.json). Each altered proposition must itself elaborate. A malformed proposition cannot count as a successful rejection.

[Inventory](audit/Inventory.lean.in) enumerates declarations, owners, imports, types and proof bodies in the compiled environment. [The evidence reader](evidence.py) follows local references and compares each resulting axiom set with the independent referee report. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The union of the four entry points must reach all modules, with the 048 subgraph checked separately. The proof-body walk checks each required route, including the two necessity witnesses. A shared import or a name in a type alone cannot discharge a proof-body route.

The two direct rejection clients must retain their successful neighbours. [WrongExact](audit/WrongExact.lean.in) tests separation, erasure, price and profile changes. [WrongBudget](audit/WrongBudget.lean.in) tests the unrestricted statement. The combined [expected diagnostics](audit/rejections.txt) fix the positions and both sides of every mismatch. Three errors concern arguments to `loss_profile`. The others concern the requested conclusions. A nonzero process exit alone fails this test. A rejected application establishes a mismatch with that proof. It does not establish the negation of the changed proposition.

## Inherited proof and credit

The seven `Triple*.lean` files are unchanged from [Paper 048](https://github.com/troytsv/project-lemma/blob/cyclic-rotations-v1.0.0/problems/048-cyclic-rotations/CREDITS.md), tag `cyclic-rotations-v1.0.0`, commit `9d8481230629051e600859f9ef2f44f4eda54a23`. They are included directly for an isolated replay. The inherited contracts run from `rotations` through `collision`. The proof uses the dimension bound, the construction at the short length and the phase arguments. The original private construction is checked against four further types.

Troy Valiyaparampil directed that research and set its verification standards. Ava and her research agents obtained the formula and a proof over the field of four elements. OpenAI Codex developed the binary argument and formalized both original bounds. The driver and readers adapt the 048 verification code. The [MIT License](../../../LICENSE) covers the program and Lean sources. Original documentation uses [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The reviews of 048 apply to that edition.

# Replaying the exact periods of Bala rows

Use Python 3.11 or later and the pinned Lean 4.36.0 toolchain in [lean-toolchain](lean-toolchain). The release source ZIP contains this numbered problem, shared audit scripts and package pins. Extract it into a fresh directory. No other Project Lemma proof or installed project skill is needed.

## Application checks

From the problem directory run

~~~sh
python3 -I -B checks/examples.py
python3 -I -B checks/literal.py
python3 -I -B checks/cycles.py
python3 -I -B checks/powers.py
python3 -I -B checks/shortening.py
~~~

* `examples.py` checks ten printed integer examples, including the failure of a coefficient inference modulo 4, the length 8 modulo 5, the triangular geometric example modulo 5 and two different periods modulo 65.
* `literal.py` evaluates 10,304 rows over 312 inputs and compares 4,490 shifts. It rejects nine wrong predictions and covers residues through modulus 16 plus signed, mixed, prime-power and zero cases.
* `cycles.py` independently computes 3,335 sums over 486 inputs. It finds a full cycle of state triples (the output and its two recurrence coefficients), takes the shortest output rotation and extends the output period backwards. The cases include 78 inputs mixing unit and nonunit components. Six output starts precede the state start and seven output periods are shorter than the state period.
* `powers.py` checks 652 finite sums and coefficient pairs for the displayed family at powers of five with exponents 1 through 8. It compares complete periods through exponent 4 and selected later rows at higher exponents. It also distinguishes the square family modulo 25.
* `shortening.py` checks the two-base example modulo 79, the examples at moduli 29, 5, 25, 1321 and 841, and three prime-power lift towers. It checks direct finite sums against a separate recurrence, output and coefficient periods, the multiplier and added term for powers of five through exponent 5, and all 29 lifts of the example base from modulus 29 to modulus 841. These are finite regression checks and are not premises of the formal proofs.

## Build and audit

Run the following in Bash from the problem directory. Use the matching Lean and Lake executables on PATH. The cache command obtains the pinned upstream libraries from their providers. The other commands use local inputs.

~~~sh
cd formal
python3 -B replay.py --sources-only
modules=$(python3 -B replay.py --cache-modules)
read -r -a module_list <<< "$modules"
lake exe cache get "${module_list[@]}"
python3 -B replay.py --preflight
python3 -u -B replay.py
~~~

The default package directory is `.lake/packages` under `formal`. For an existing dependency cache, omit the Lake command and pass `--packages` with its packages directory and `--lean` with the matching executable to the last two commands. Use short scratch paths on Windows. The replay checks the compiler commit, [manifest](lake-manifest.json), nine dependency revisions, application files, [source hashes](proof-inputs.json), generated [statement file](../Statement.lean) and complete local import closure.

The proof contains 27 Lean source modules. To keep the dependency cache read-only, the script compiles the unmodified [mathlib local-ring instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ZMod/LocalRing.lean) by Nicola Falciola into temporary support storage under the name `LocalRing`. It verifies the source digest with line endings normalized. That upstream module is outside the 27 paper modules. Its use is included in transitive axiom checking. Use the supplied replay script to set up this import.

The build uses one Lean worker, an empty directory, warnings as errors and a 4,000 MB per-process limit. It verifies the exact types and transitive axioms of the declarations and expected propositions. The referee pass checks the module inventory, every local kernel declaration including private helpers, and the statement file against compiled proofs. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Altered statements are tried only after positive checks. Each expected rejection is matched to its intended type difference.

## From the formulas to the contracts

The [17-claim inventory](theorem-contracts.json) includes definitions in [Expected.lean](Expected.lean) that import only mathlib. Expand those definitions to inspect the quantified statements. The statement file imports the proof modules so the shared verifier can check the types against their actual declarations.

| Contract | Paper | Lean declaration | Dependency path |
| --- | --- | --- | --- |
| all | Theorem 1 | Checked.all | [Global](Global.lean) casts the integer sum into residue rings and combines the prime-power results by maximum and lcm. [Equivalence](Equivalence.lean) identifies the computed quantities with the independent definitions. |
| positive | Theorem 1 | Checked.pos | Positive local periods and the nonzero lcm, including modulus 1. |
| sharp | Theorem 1 | Checked.sharp | [Families](Families.lean) gives simultaneous attainment and minimality even if later shifts or longer periods are allowed. |
| triangular and square | Sections 1 and 4 | Checked.triangle and Checked.square | [Physical](Physical.lean) identifies each weight with the original exponent. Families transports both finite sums, including the product endpoints. |
| local-five | Lemma 2 | Checked.five | [Rows](Rows.lean) derives four equations from five matched pairs. [Pilot](Pilot.lean) proves the local-ring elimination. The contract specializes the universe of the general lemma to ordinary small rings. |
| triangular-five and square-five | Section 4 | BalaPilot.triangular and BalaPilot.square | Physical checks the literal first five row pairs. In the square case the exceptional prime power is 5 and the residue is 3. |
| five-lift | Theorem 3 | BalaLift.cancellation | [FiveLift](FiveLift.lean) constructs the root and proves its order. [FivePeriods](FivePeriods.lean) compares the integer sum with both literal coefficients. [LiftBridge](LiftBridge.lean) proves equivalence with the separately specified positive-shift version. |

For units, [UnitPeriod](UnitPeriod.lean) moves a late return back to row 1. [UnitExact](UnitExact.lean) proves the geometric exception and the exact converse. For nonunits, [NilDefect](NilDefect.lean) factors the two-term defect and proves both tie corrections. [NilStart](NilStart.lean) proves that its last nonzero value is the sharp obstruction for every period. [PrimePower](PrimePower.lean) supplies the dichotomy and nilpotence bound.

## Shorter periods and the five-row test

| Claim ID | Paper location | Checked declaration | Proof module |
| --- | --- | --- | --- |
| `spectrum-physical` | [Theorem 4 in Section 6](../paper/shortening.tex), label `half` | `Spectrum.physical` | [Original.lean](Original.lean) |
| `spectrum-shift-lengths` | Exact shifts for the two periods in Theorem 4 in [shortening.tex](../paper/shortening.tex) | `Spectrum.shift_lengths` | [Original.lean](Original.lean) |
| `spectrum-tower` | [Theorem 5 in Section 7](../paper/shortening.tex), existence and converse | `Spectrum.tower` | [Tower.lean](Tower.lean) |
| `spectrum-prime-at-conditional` | Prime case of the possible-length result in [shortening.tex](../paper/shortening.tex) | `Spectrum.primeAt` | [BySpacing.lean](BySpacing.lean) |
| `spectrum-power-at-conditional` | Prime-power case of the possible-length result in [shortening.tex](../paper/shortening.tex) | `Spectrum.powerAt` | [BySpacing.lean](BySpacing.lean) |
| `spectrum-criterion` | Fixed-modulus criterion in [shortening.tex](../paper/shortening.tex) | `Spectrum.criterion` | [Exceptions.lean](Exceptions.lean) |
| `spectrum-solutions` | Explicit residue and spacing solutions, including uniqueness for Theorem 5, in [shortening.tex](../paper/shortening.tex) | `Spectrum.solutions` | [Targets.lean](Targets.lean) |
| `five-comparisons-sharp` | The modulo 79 example under “Are five comparisons needed?” in [paper.tex](../paper/paper.tex) | `StrictRows.sharp` | [Four.lean](Four.lean) |

The two possible-length claims are conditional. Both `Spectrum.primeAt` and `Spectrum.powerAt` take `PrimitiveSigns u` as an explicit input. This is the stated two-sign prime-divisor assertion from Grechkoseeva's Theorem 2. The formal proofs derive the prime and prime-power consequences from that input. They do not prove the cited number-theoretic assertion. The fixed-modulus criterion and explicit solutions remain separate formal results.

The modulo 79 example establishes that five matched rows are necessary for the local lemma with two arbitrary units `b` and `c`. The example has `b = 39`, `c = 58` and shift `109`. Its first four comparisons match while the fifth fails. Here `b` is not a power of `c` modulo 79. The example therefore does not settle whether four comparisons suffice under the special relation `b = c^t` used by the Bala rows.

## Altered-type checks

The replay checks 45 intentionally changed propositions after all 17 exact contracts pass. Eight mutations target the first eight claims, 25 target the two lifting claims in [lift_controls.py](../checks/lift_controls.py), and 12 target the eight claims in the second table. The lift tests include an independent base for the coefficient pair and interchanged divisors. The spectrum mutations change the local period, spacing, exponent, prime-power lift, residue criterion, solution formula or the modulo 79 comparison count. A weaker true statement is also a mismatch. Rejection establishes a difference in type. An altered proposition can still be true.

## Rebuild the paper

From the problem directory with a LaTeX installation providing the standard recommended packages and fonts, run

~~~sh
cd paper
pdflatex -halt-on-error -interaction=batchmode paper
bibtex paper
pdflatex -halt-on-error -interaction=batchmode paper
pdflatex -halt-on-error -interaction=batchmode paper
~~~

Inspect `paper.log` and `paper.blg` for unresolved references and missing citations. The distributed PDF was typeset with cached Tectonic and `SOURCE_DATE_EPOCH=1797076800`. Different engines can produce different bytes. For the committed PDF use the checksum in the release manifest. The workflow packages a committed Git revision, compares the complete ZIP and PDF to that tree, builds the proof inside the extracted source, and matches the audit receipt to the source digest.

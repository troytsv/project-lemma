import Spec014
import SubgroupSpec014
import SpanSpec014
import CosetSpec014

/-!
# Problem 014 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Spec014.lean` for the dihedral basis and subgroup claims,
and `formal/SpanSpec014.lean` and `formal/CosetSpec014.lean` for the
progression and coset contracts.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Dihedral014.lower`. -/
def claim_physical_lower : Prop :=
  Spec014.lower

/-- Proof: `Dihedral014.upper`. -/
def claim_physical_upper : Prop :=
  Spec014.upper

/-- Proof: `Dihedral014.interval`. -/
def claim_physical_interval : Prop :=
  Spec014.interval

/-- Proof: `Dihedral014.subgroup_bridge`. -/
def claim_physical_subgroup_normalization : Prop :=
  Spec014.subgroupBridge

/-- Proof: `SpanResults014.uniform`. -/
def claim_uniform_physical_progression_span : Prop :=
  SpanSpec014.Uniform

/-- Proof: `SpanResults014.asymptotic`. -/
def claim_asymptotic_physical_progression_span : Prop :=
  SpanSpec014.Asymptotic

/-- Proof: `SpanResults014.order242`. -/
def claim_order_242_physical_progression_spans : Prop :=
  SpanSpec014.Order242

/-- Proof: `Normalized014.normalized_missing`. -/
def claim_normalized_grid_exclusion : Prop :=
  Spec014.normalizedFailure

/-- Proof: `Dihedral014.no_coset_basis`. -/
def claim_physical_coset_exclusion : Prop :=
  Spec014.subgroupConclusion

/-- Proof: `Dihedral014.coset_minimum`. -/
def claim_exact_coset_minimum : Prop :=
  CosetSpec014.minimum

end RefereeStatement

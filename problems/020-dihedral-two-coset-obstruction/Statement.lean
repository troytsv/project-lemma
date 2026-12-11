import Spec020
import Problem020
import Five020
import SpecOneOverlap020
import PhysicalChecks020
import PhysicalBranch020
import PhysicalThirtyOne020

/-!
# Problem 020 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Two020.no_two_cosets`. -/
def claim_physical_two_coset_exclusion : Prop :=
  Spec020.exclusion

/-- Proof: `Two020.exists_two_coset_basis_five`. -/
def claim_sharp_prime_five : Prop :=
  Spec020.five

/-- Proof: `OneOverlap020.PhysicalSpecification.excludes_5_10_at_seven`. -/
def claim_one_overlap_exclusion_seven : Prop :=
  SpecOneOverlap020.seven

/-- Proof: `OneOverlap020.PhysicalSpecification.excludes_10_17_at_thirteen`. -/
def claim_one_overlap_exclusion_thirteen : Prop :=
  SpecOneOverlap020.thirteen

/-- Proof: `OneOverlap020.PhysicalSpecification.excludes_26_37_at_thirty_one`. -/
def claim_one_overlap_exclusion_thirty_one : Prop :=
  SpecOneOverlap020.thirtyOne

/-- Proof: `OneOverlap020.PhysicalSpecification.exists_sharp_one_surplus_at_three`. -/
def claim_one_overlap_sharp_three : Prop :=
  SpecOneOverlap020.three

/-- Proof: `OneOverlap020.PhysicalSpecification.excludes_sharp_split_of_checked_branches`. -/
def claim_one_overlap_branch_bridge : Prop :=
  SpecOneOverlap020.branchBridge

end RefereeStatement

import Spec020
import Problem020
import Five020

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

end RefereeStatement

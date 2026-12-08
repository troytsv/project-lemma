import Specification

/-!
# Problem 007 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Specification.lean`. `BasisSizes G` is the set of cardinalities
of subsets whose quotients cover all of G.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `DihedralSquare.odd_prime_lower_bound`. -/
def claim_universal_lower_bound : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ k : ℕ, k ∈ DihedralSpec.BasisSizes (DihedralGroup (p*p)) → 2*p+1 ≤ k

/-- Proof: `DihedralSquare.exact_order_98`. -/
def claim_exact_dihedral_order_98 : Prop :=
  IsLeast (DihedralSpec.BasisSizes (DihedralGroup 49)) 15

end RefereeStatement

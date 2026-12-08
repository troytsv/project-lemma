import Physical

/-!
# Problem 008 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Physical.lean` for `petersen`, `Admissible`, and
`HasGapLabeling`. Admissibility requires unequal neighbor-label gaps at adjacent vertices.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `PetersenGap.odd_strip_family`. -/
def claim_uniform_odd_step : Prop :=
  ∀ n k : ℕ, 3 ≤ k → Odd k → 9*k ≤ n → Odd n → IsLeast {q : ℕ | PetersenGap.HasGapLabeling
    (PetersenGap.petersen n k) q} 3

/-- Proof: `PetersenGap.fixed_odd_steps`. -/
def claim_three_complete_odd_steps : Prop :=
  ∀ n k : ℕ, (k=3 ∨ k=5 ∨ k=7) → 2*k<n → Odd n → IsLeast {q : ℕ | PetersenGap.HasGapLabeling
    (PetersenGap.petersen n k) q} 3

end RefereeStatement

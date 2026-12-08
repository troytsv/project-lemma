import Rectangle

/-!
# Problem 010 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Rectangle.lean` for `Rectangle.pos` (a symbol's position
in a row) and `imbalance` (the sum of centered absolute pair distances).
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `LatinRectangle.finite_lower_bound`. -/
def claim_finite_imbalance : Prop :=
  ∀ {k n : ℕ}, 0 < k → ∀ L : LatinRectangle.Rectangle k n, (n : ℚ)^3 - n - 2*k*n*((n : ℚ)+1) ≤ 12 *
    ∑ u : Fin n, ∑ v : Fin n, if u < v then |(∑ i : Fin k, |((L.pos i u).val : ℚ) - (L.pos i
    v).val|) - k*((n : ℚ)+1)/3| else 0

/-- Proof: `LatinRectangle.asymptotic_lower_bound`. -/
def claim_asymptotic_imbalance : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ L : LatinRectangle.Rectangle k n, (1/12 - ε)
    * (n : ℚ)^3 ≤ LatinRectangle.imbalance L

end RefereeStatement

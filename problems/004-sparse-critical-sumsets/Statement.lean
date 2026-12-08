import Specification

/-!
# Problem 004 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Specification.lean` for `progressionFree` and the sets
`reflected` (2B−B), `restricted` (a+b with a≠b), and `sums`.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `SparseCritical.integer_reflection_expansion`. -/
def claim_integer_reflection_expansion : Prop :=
  SparseSpec.integerExpansion

/-- Proof: `SparseCritical.prime_reflection_expansion`. -/
def claim_prime_reflection_expansion : Prop :=
  SparseSpec.modularExpansion

/-- Proof: `SparseCritical.excluded_top_endpoint`. -/
def claim_critical_top_endpoint : Prop :=
  SparseSpec.excludedEndpoint

/-- Proof: `SparseTriangle.uniform_prime_expansion`. -/
def claim_uniform_prime_reflection_growth : Prop :=
  ∃ threshold : ℕ, ∀ (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)), threshold < p → 5 ≤ B.card →
    SparseSpec.progressionFree B → 3 * B.card ≤ (SparseSpec.reflected B).card

/-- Proof: `SparseTriangle.uniform_excluded_endpoint`. -/
def claim_uniform_prime_endpoint : Prop :=
  ∃ threshold : ℕ, ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), threshold < p → 5 ≤ B.card →
    A.card + 2 * B.card ≤ p + 1 → (SparseSpec.restricted A B).card = A.card + B.card - 2 →
    (SparseSpec.sums A B).card ≠ p - 1

/-- Proof: `SparseCritical.prime_reflection_expansion_of_integerFreimanThree`. -/
def claim_integer_freiman_three_reflection_growth : Prop :=
  ∀ {p : ℕ} (B : Finset (ZMod p)), 5 ≤ B.card → SparseSpec.progressionFree B → (∃ f : ZMod p → ℤ,
    Set.InjOn f (B : Set (ZMod p)) ∧ ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, ∀ e ∈ B, ∀ j ∈ B, a + b + c
    = d + e + j ↔ f a + f b + f c = f d + f e + f j) → 3 * B.card ≤ (SparseSpec.reflected B).card

/-- Proof: `SparseCritical.excluded_top_endpoint_of_integerFreimanThree`. -/
def claim_integer_freiman_three_endpoint : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)), 5 ≤ B.card → (∃ f : ZMod p → ℤ, Set.InjOn f (B :
    Set (ZMod p)) ∧ ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, ∀ e ∈ B, ∀ j ∈ B, a + b + c = d + e + j ↔ f
    a + f b + f c = f d + f e + f j) → A.card + 2 * B.card ≤ p + 1 → (SparseSpec.restricted A
    B).card = A.card + B.card - 2 → (SparseSpec.sums A B).card ≠ p - 1

/-- Proof: `SparseCritical.order_two_can_lose_reflection_collision`. -/
def claim_order_two_obstruction : Prop :=
  ∃ (x : Fin 5 → ZMod 53) (f : Fin 5 → ℤ), Function.Injective x ∧ Function.Injective f ∧ (∀ a b c d,
    x a + x b = x c + x d ↔ f a + f b = f c + f d) ∧ x 0 + x 0 - x 1 = x 1 + x 1 - x 2 ∧ f 0 + f 0 -
    f 1 ≠ f 1 + f 1 - f 2

/-- Proof: `FivePoint.no_five_at_small_prime`. -/
def claim_no_five_point_progression_free_set_at_small_primes : Prop :=
  ∀ {p : ℕ} [Fact p.Prime], p ≤ 13 → ∀ (B : Finset (ZMod p)), B.card = 5 →
    SparseSpec.progressionFree B → False

/-- Proof: `FivePoint.sharp_at_seventeen`. -/
def claim_sharp_five_point_reflections_at_17 : Prop :=
  ∃ B : Finset (ZMod 17), B.card = 5 ∧ SparseSpec.progressionFree B ∧ (SparseSpec.reflected B).card
    = 16

/-- Proof: `FivePoint.sharp_at_nineteen`. -/
def claim_sharp_five_point_reflections_at_19 : Prop :=
  ∃ B : Finset (ZMod 19), B.card = 5 ∧ SparseSpec.progressionFree B ∧ (SparseSpec.reflected B).card
    = 17

/-- Proof: `FivePoint.sharp_at_twenty_three`. -/
def claim_sharp_five_point_reflections_at_23 : Prop :=
  ∃ B : Finset (ZMod 23), B.card = 5 ∧ SparseSpec.progressionFree B ∧ (SparseSpec.reflected B).card
    = 17

/-- Proof: `FivePoint.all_prime_reflection_bound`. -/
def claim_all_prime_five_point_reflection_growth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)), B.card = 5 → SparseSpec.progressionFree B → (if p
    = 17 then 16 else 17) ≤ (SparseSpec.reflected B).card

/-- Proof: `FivePoint.reflection_bound_at_least_nineteen`. -/
def claim_five_point_reflection_growth_at_least_nineteen : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 19 ≤ p → ∀ (B : Finset (ZMod p)), B.card = 5 →
    SparseSpec.progressionFree B → 17 ≤ (SparseSpec.reflected B).card

/-- Proof: `FivePoint.all_prime_excluded_endpoint`. -/
def claim_all_prime_five_point_endpoint : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), B.card = 5 → A.card + 2 * B.card ≤ p + 1 →
    (SparseSpec.restricted A B).card = A.card + B.card - 2 → (SparseSpec.sums A B).card ≠ p - 1

end RefereeStatement

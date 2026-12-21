import Answer
import Tests

/-!
# Problem 027 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `SmallSeven.impossible`. -/
def claim_exclude_fifteen : Prop :=
  ¬ ∃ F : Fin 15 → Finset (Fin 23), (∀ i, (F i).card ≤ 7) ∧
    (∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i)

/-- Proof: `SmallSeven.atTwentyThree`. -/
def claim_minimum_on_twenty_three : Prop :=
  ∀ m : ℕ, (∃ F : Fin m → Finset (Fin 23), (∀ i, (F i).card ≤ 7) ∧
    ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i) ↔ 16 ≤ m

/-- Proof: `SmallSeven.atTwentyTwo`. -/
def claim_minimum_on_twenty_two : Prop :=
  ∀ m : ℕ, (∃ F : Fin m → Finset (Fin 22), (∀ i, (F i).card ≤ 7) ∧
    ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i) ↔ 13 ≤ m

/-- Proof: `SmallSeven.limit`. -/
def claim_maximum_for_fifteen : Prop :=
  ∀ n : ℕ, (∃ F : Fin 15 → Finset (Fin n), (∀ i, (F i).card ≤ 7) ∧
    ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i) ↔ n ≤ 22

/-- Proof: `SmallSeven.plateau`. -/
def claim_three_equal_maxima : Prop :=
  ∀ m n : ℕ, 13 ≤ m → m ≤ 15 →
    ((∃ F : Fin m → Finset (Fin n), (∀ i, (F i).card ≤ 7) ∧
      ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i) ↔ n ≤ 22)

/-- Proof: `SmallSeven.full23`. -/
def claim_sixteen_distinct_blocks : Prop :=
  ∃ F : Fin 16 → Finset (Fin 23), (∀ i, (F i).card = 7) ∧
    (∀ i j, i ≠ j → F i ≠ F j) ∧ ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i

/-- Proof: `SmallSeven.full22`. -/
def claim_thirteen_distinct_blocks : Prop :=
  ∃ F : Fin 13 → Finset (Fin 22), (∀ i, (F i).card = 7) ∧
    (∀ i j, i ≠ j → F i ≠ F j) ∧ ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i

/-- Proof: `SmallSeven.oneExtra`. -/
def claim_one_extra_place : Prop :=
  ∃ F : Fin 15 → Finset (Fin 23), (F 0).card = 8 ∧ (∀ i, i ≠ 0 → (F i).card = 7) ∧
    ∀ a b, a ≠ b → ∃ i, a ∈ F i ∧ b ∈ F i

end RefereeStatement

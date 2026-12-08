import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Problem 001 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

A point has load equal to the sum of the weights of its incident sets.
The scaled covering claims state pair coverage and block size directly.
-/

open Finset

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `MillsFourteen.mills_eq_seven_twentyThree`. -/
def claim_mills_load : Prop :=
  sInf {c : ℝ | ∃ (s : Finset (Finset (Fin 14))) (w : Finset (Fin 14) → ℝ),
      (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∀ p ∈ s, 0 ≤ w p) ∧ (∑ p ∈ s, w p) = 1 ∧
      c = univ.sup' univ_nonempty (fun i : Fin 14 => ∑ p ∈ s, if i ∈ p then w p else 0)} =
        (7 / 23 : ℝ)

/-- Proof: `MillsFourteen.fractional_matching_maximum`. -/
def claim_fractional_matching : Prop :=
  IsGreatest {m : ℝ | ∃ (s : Finset (Finset (Fin 14))) (w : Finset (Fin 14) → ℝ),
      (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∀ p ∈ s, 0 ≤ w p) ∧
      (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then w p else 0) ≤ 1) ∧
      (∑ p ∈ s, w p) = m} (23 / 7)

/-- Proof: `MillsFourteen.witness_mem_millsValues`. -/
def claim_load_attainment : Prop :=
  ∃ (s : Finset (Finset (Fin 14))) (w : Finset (Fin 14) → ℝ),
      (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∀ p ∈ s, 0 ≤ w p) ∧ (∑ p ∈ s, w p) = 1 ∧
      (7 / 23 : ℝ) = univ.sup' univ_nonempty (fun i : Fin 14 => ∑ p ∈ s, if i ∈ p then w p else 0)

/-- Proof: `MillsFourteen.covering_card_lower_bound`. -/
def claim_covering_lower_bound : Prop :=
  ∀ {v k b : ℕ}, 2 ≤ v → 23 * k < 7 * v →
    ∀ B : Fin b → Finset (Fin v), (∀ i, (B i).card ≤ k) →
    (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) → 15 ≤ b

/-- Proof: `MillsFourteen.covering70_exact_scaled`. -/
def claim_exact_70_scaled : Prop :=
  ∀ {n : ℕ}, 0 < n →
      IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin (70 * n)),
        (∀ i, (B i).card = 21 * n) ∧ (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)} 15

/-- Proof: `MillsFourteen.covering69_exact_scaled`. -/
def claim_exact_69_scaled : Prop :=
  ∀ {n : ℕ}, 0 < n →
      IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin (69 * n)),
        (∀ i, (B i).card = 21 * n) ∧ (∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)} 14

/-- Proof: `MillsFourteen.noFourteenBlockCover`. -/
def claim_no_fourteen_block_cover : Prop :=
  ∀ blocks : Fin 14 → Finset (Fin 70),
      (∀ i, (blocks i).card = 21) →
      ¬ (∀ x y : Fin 70, x ≠ y → ∃ i, x ∈ blocks i ∧ y ∈ blocks i)

end RefereeStatement

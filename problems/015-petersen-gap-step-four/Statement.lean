import PeriodInsertion

/-!
# Problem 015 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Physical.lean` for `petersen` and `HasGapLabeling`,
and `formal/PeriodInsertion.lean` for `matchingPrefix` and `insertBlock`.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `PetersenGap.StepFour.gapNumber`. -/
def claim_physical_gap_number : Prop :=
  ∀ n : ℕ, 9 ≤ n → IsLeast {q : ℕ | PetersenGap.HasGapLabeling (PetersenGap.petersen n 4) q} 3

/-- Proof: `PetersenGap.StepFour.constantOuter`. -/
def claim_constant_minimum_outer_rim : Prop :=
  ∀ n : ℕ, 9 ≤ n → n ≠ 9 → n ≠ 12 → n ≠ 17 → ∃ l : PetersenGap.Vertex n → Fin 3,
    PetersenGap.Admissible (PetersenGap.petersen n 4) (fun v => (l v).val) ∧ ∀ z : ZMod n, l
    (z,false) = 0

/-- Proof: `PetersenGap.evenStep_noTwo`. -/
def claim_even_step_lower_bound : Prop :=
  ∀ {n k q : ℕ}, 0 < k → 2*k < n → Even k → q ≤ 2 → ¬ PetersenGap.HasGapLabeling
    (PetersenGap.petersen n k) q

/-- Proof: `PetersenGap.insertion_windows`. -/
def claim_cyclic_window_insertion : Prop :=
  ∀ {α : Type} (W n d : ℕ) (w : ℕ → α), W+d ≤ n → PetersenGap.matchingPrefix W d w → ∀ i < n+d, ∃ j
    < n, ∀ t ≤ W, PetersenGap.insertBlock d w ((i+t)%(n+d)) = w ((j+t)%n)

/-- Proof: `PetersenGap.extendByPeriod`. -/
def claim_iterated_period : Prop :=
  ∀ {n k d : ℕ}, 0 < k → 3*k+d ≤ n → ∀ w : ℕ → PetersenGap.Col, PetersenGap.GoodWord n k w →
    PetersenGap.matchingPrefix (3*k) d w → ∀ r : ℕ, ∃ v, PetersenGap.GoodWord (n+d*r) k v ∧
    PetersenGap.matchingPrefix (3*k) d v ∧ ∀ i, ∃ j, v i = w j

end RefereeStatement

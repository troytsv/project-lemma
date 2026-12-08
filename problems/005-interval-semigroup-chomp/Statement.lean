import Specification

/-!
# Problem 005 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Chomp.lean` for legal positions and moves, and
`formal/Specification.lean` for `WinsBy` and `SecondWins`.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game7K3.verdict`. -/
def claim_7_3_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 7 3 50

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game7K3.physical`. -/
def claim_7_3_physical : Prop :=
  50 ∈ IntervalChomp.Available 7 3 ∧ IntervalChomp.Losing 7 3 (IntervalChomp.move 7 3
    (IntervalChomp.Available 7 3) 50)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game8K4.verdict`. -/
def claim_8_4_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 8 4

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game8K4.physical`. -/
def claim_8_4_physical : Prop :=
  IntervalChomp.Losing 8 4 (IntervalChomp.Available 8 4)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game9K5.verdict`. -/
def claim_9_5_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 9 5

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game9K5.physical`. -/
def claim_9_5_physical : Prop :=
  IntervalChomp.Losing 9 5 (IntervalChomp.Available 9 5)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game10K3.verdict`. -/
def claim_10_3_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 10 3 55

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game10K3.physical`. -/
def claim_10_3_physical : Prop :=
  55 ∈ IntervalChomp.Available 10 3 ∧ IntervalChomp.Losing 10 3 (IntervalChomp.move 10 3
    (IntervalChomp.Available 10 3) 55)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game10K5.verdict`. -/
def claim_10_5_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 10 5

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game10K5.physical`. -/
def claim_10_5_physical : Prop :=
  IntervalChomp.Losing 10 5 (IntervalChomp.Available 10 5)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game10K6.verdict`. -/
def claim_10_6_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 10 6

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game10K6.physical`. -/
def claim_10_6_physical : Prop :=
  IntervalChomp.Losing 10 6 (IntervalChomp.Available 10 6)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game11K5.verdict`. -/
def claim_11_5_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 11 5 97

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game11K5.physical`. -/
def claim_11_5_physical : Prop :=
  97 ∈ IntervalChomp.Available 11 5 ∧ IntervalChomp.Losing 11 5 (IntervalChomp.move 11 5
    (IntervalChomp.Available 11 5) 97)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game11K7.verdict`. -/
def claim_11_7_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 11 7

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game11K7.physical`. -/
def claim_11_7_physical : Prop :=
  IntervalChomp.Losing 11 7 (IntervalChomp.Available 11 7)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K3.verdict`. -/
def claim_12_3_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 12 3 88

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K3.physical`. -/
def claim_12_3_physical : Prop :=
  88 ∈ IntervalChomp.Available 12 3 ∧ IntervalChomp.Losing 12 3 (IntervalChomp.move 12 3
    (IntervalChomp.Available 12 3) 88)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K4.verdict`. -/
def claim_12_4_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 12 4 171

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K4.physical`. -/
def claim_12_4_physical : Prop :=
  171 ∈ IntervalChomp.Available 12 4 ∧ IntervalChomp.Losing 12 4 (IntervalChomp.move 12 4
    (IntervalChomp.Available 12 4) 171)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K6.verdict`. -/
def claim_12_6_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 12 6

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K6.physical`. -/
def claim_12_6_physical : Prop :=
  IntervalChomp.Losing 12 6 (IntervalChomp.Available 12 6)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K7.verdict`. -/
def claim_12_7_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 12 7

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K7.physical`. -/
def claim_12_7_physical : Prop :=
  IntervalChomp.Losing 12 7 (IntervalChomp.Available 12 7)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K8.verdict`. -/
def claim_12_8_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 12 8

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game12K8.physical`. -/
def claim_12_8_physical : Prop :=
  IntervalChomp.Losing 12 8 (IntervalChomp.Available 12 8)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K3.verdict`. -/
def claim_13_3_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 13 3 87

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K3.physical`. -/
def claim_13_3_physical : Prop :=
  87 ∈ IntervalChomp.Available 13 3 ∧ IntervalChomp.Losing 13 3 (IntervalChomp.move 13 3
    (IntervalChomp.Available 13 3) 87)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K5.verdict`. -/
def claim_13_5_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 13 5 61

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K5.physical`. -/
def claim_13_5_physical : Prop :=
  61 ∈ IntervalChomp.Available 13 5 ∧ IntervalChomp.Losing 13 5 (IntervalChomp.move 13 5
    (IntervalChomp.Available 13 5) 61)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K7.verdict`. -/
def claim_13_7_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 13 7 163

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K7.physical`. -/
def claim_13_7_physical : Prop :=
  163 ∈ IntervalChomp.Available 13 7 ∧ IntervalChomp.Losing 13 7 (IntervalChomp.move 13 7
    (IntervalChomp.Available 13 7) 163)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K9.verdict`. -/
def claim_13_9_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 13 9

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game13K9.physical`. -/
def claim_13_9_physical : Prop :=
  IntervalChomp.Losing 13 9 (IntervalChomp.Available 13 9)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K5.verdict`. -/
def claim_14_5_verdict : Prop :=
  IntervalChomp.Spec.WinsBy 14 5 152

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K5.physical`. -/
def claim_14_5_physical : Prop :=
  152 ∈ IntervalChomp.Available 14 5 ∧ IntervalChomp.Losing 14 5 (IntervalChomp.move 14 5
    (IntervalChomp.Available 14 5) 152)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K7.verdict`. -/
def claim_14_7_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 14 7

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K7.physical`. -/
def claim_14_7_physical : Prop :=
  IntervalChomp.Losing 14 7 (IntervalChomp.Available 14 7)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K8.verdict`. -/
def claim_14_8_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 14 8

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K8.physical`. -/
def claim_14_8_physical : Prop :=
  IntervalChomp.Losing 14 8 (IntervalChomp.Available 14 8)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K9.verdict`. -/
def claim_14_9_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 14 9

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K9.physical`. -/
def claim_14_9_physical : Prop :=
  IntervalChomp.Losing 14 9 (IntervalChomp.Available 14 9)

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K10.verdict`. -/
def claim_14_10_verdict : Prop :=
  IntervalChomp.Spec.SecondWins 14 10

/-- Proof: `IntervalChomp.Periodic.Symbolic.Game14K10.physical`. -/
def claim_14_10_physical : Prop :=
  IntervalChomp.Losing 14 10 (IntervalChomp.Available 14 10)

end RefereeStatement

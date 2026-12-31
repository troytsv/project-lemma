import SixData
import SixFamily

/-!
# Problem 046 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `SixData.points`. -/
def claim_coordinates : Prop :=
  (List.finRange 6).map (fun i => (SixModel.label i, SixModel.plane i 0, SixModel.plane i 1)) =
  [(0,2,0), (3,0,1), (4,1,1), (5,2,1), (10,2,2), (16,3,3)]

/-- Proof: `SixData.decode`. -/
def claim_labels : Prop :=
  ∀ i, SixModel.plane i 0 + 5 * SixModel.plane i 1 - 2 = SixModel.label i

/-- Proof: `SixData.pair_list`. -/
def claim_sums : Prop :=
  SixData.sums.mergeSort (fun x y => decide (x ≤ y)) =
  [0,3,4,5,6,7,8,8,9,10,10,13,14,15,16,19,20,20,21,26,32]

/-- Proof: `SixData.pair_counts`. -/
def claim_counts : Prop :=
  SixData.sums.length = 21 ∧ SixData.sums.eraseDups.length = 18

/-- Proof: `SixData.midpoints`. -/
def claim_cycle : Prop :=
  SixModel.label 1 + SixModel.label 3 = 2 * SixModel.label 2 ∧
  SixModel.label 0 + SixModel.label 4 = 2 * SixModel.label 3 ∧
  SixModel.label 2 + SixModel.label 5 = 2 * SixModel.label 4

/-- Proof: `SixModel.unit_minor`. -/
def claim_noncollinear : Prop :=
  (SixModel.plane 3 0 - SixModel.plane 2 0) * (SixModel.plane 4 1 - SixModel.plane 2 1) -
  (SixModel.plane 3 1 - SixModel.plane 2 1) * (SixModel.plane 4 0 - SixModel.plane 2 0) = 1

/-- Proof: `SixModel.plane_spans`. -/
def claim_spanning : Prop :=
  SixModel.Spans SixModel.plane

/-- Proof: `SixModel.hyperplane`. -/
def claim_upper : Prop :=
  ∀ (n : Nat) (F : SixModel.Model (n+3)), SixModel.Iso F →
  ∃ a : SixModel.Vec (n+3), (∃ t, a t ≠ 0) ∧ ∃ b : Int, ∀ i, SixModel.dot (n+3) a (F i) = b

/-- Proof: `SixModel.rank_two`. -/
def claim_rank : Prop :=
  (∃ F : SixModel.Model 2, SixModel.Iso F ∧ SixModel.Spans F) ∧
  ∀ (d : Nat) (F : SixModel.Model d), SixModel.Iso F → SixModel.Spans F → d ≤ 2

/-- Proof: `SixData.width`. -/
def claim_width : Prop :=
  ∀ (f : Fin 6 → Int) (b : Int), SixModel.Preserves f →
  (∀ i, b ≤ f i ∧ f i ≤ b + 2) → ∀ i j, f i = f j

/-- Proof: `SixModel.no_scalar`. -/
def claim_one_axis : Prop :=
  ∀ f : Fin 6 → Int, (∀ i, 0 ≤ f i ∧ f i ≤ 8) →
  (∀ i j k l, f i + f j = f k + f l →
    SixModel.label i + SixModel.label j = SixModel.label k + SixModel.label l) → False

/-- Proof: `SixModel.exact_cost`. -/
def claim_exact : Prop :=
  (SixModel.Iso SixModel.plane ∧ SixModel.Box SixModel.plane 2 2) ∧
  ∀ (F : SixModel.Model 2) (a b : Nat), SixModel.Iso F → SixModel.Box F a b → 4 ≤ a + b

/-- Proof: `SixModel.counterexample`. -/
def claim_failure : Prop :=
  (∀ i j : Fin 6, SixModel.label i = SixModel.label j → i = j) ∧ SixModel.RankTwo ∧
  ¬ ∃ (F : SixModel.Model 2) (a b : Nat), SixModel.Iso F ∧ SixModel.Box F a b ∧ a + b ≤ 6 - 2 - 1

/-- Proof: `SixClient.labels`. -/
def claim_literal_labels : Prop :=
  ∀ i : Fin 6, SixClient.source i = SixModel.label i

/-- Proof: `SixClient.correspondence`. -/
def claim_literal_model : Prop :=
  ∀ {d : Nat} (F : Fin 6 → Fin d → Int), SixClient.Corresponds F ↔ SixModel.Iso F

/-- Proof: `SixClient.full_iff`. -/
def claim_literal_span : Prop :=
  ∀ {d : Nat} (F : Fin 6 → Fin d → Int), SixClient.Full F ↔ SixModel.Spans F

/-- Proof: `SixClient.box_iff`. -/
def claim_literal_box : Prop :=
  ∀ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
  SixClient.Within F e ↔ SixModel.Box F (e 0) (e 1)

/-- Proof: `SixClient.literal_rank`. -/
def claim_literal_rank : Prop :=
  (∀ i j, SixClient.source i = SixClient.source j → i = j) ∧
  (∃ F : Fin 6 → Fin 2 → Int, SixClient.Corresponds F ∧ SixClient.Full F) ∧
  (∀ (d : Nat) (F : Fin 6 → Fin d → Int), SixClient.Corresponds F → SixClient.Full F → d ≤ 2)

/-- Proof: `SixClient.literal_cost`. -/
def claim_literal_cost : Prop :=
  (∃ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
    SixClient.Corresponds F ∧ SixClient.Within F e ∧ e 0 + e 1 = 4) ∧
  (∀ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
    SixClient.Corresponds F → SixClient.Within F e → 4 ≤ e 0 + e 1)

/-- Proof: `SixClient.printed_budget`. -/
def claim_literal_budget : Prop :=
  ¬ ∃ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
  SixClient.Corresponds F ∧ SixClient.Within F e ∧ e 0 + e 1 ≤ 6 - 2 - 1

/-- Proof: `SixClient.spurious`. -/
def claim_collision : Prop :=
  SixClient.source 1 + SixClient.source 5 ≠ SixClient.source 3 + SixClient.source 3 ∧
  ∀ t, SixClient.folded 1 t + SixClient.folded 5 t = SixClient.folded 3 t + SixClient.folded 3 t

/-- Proof: `SixClient.adverse`. -/
def claim_forward : Prop :=
  (∀ i j, SixClient.folded i = SixClient.folded j → i = j) ∧ SixClient.Forward SixClient.folded ∧
  SixClient.Within SixClient.folded SixClient.cheap ∧ SixClient.cheap 0 + SixClient.cheap 1 = 3 ∧
  ¬ SixClient.Corresponds SixClient.folded

/-- Proof: `SixClient.forward_bound_false`. -/
def claim_forward_limit : Prop :=
  ¬ (∀ (F : Fin 6 → Fin 2 → Int) (e : Fin 2 → Nat),
    (∀ i j, F i = F j → i = j) → SixClient.Forward F → SixClient.Within F e → 4 ≤ e 0 + e 1)

/-- Proof: `SixFamily.step`. -/
def claim_recursion : Prop :=
  ∀ k : Nat, SixFamily.points (k+1) = SixFamily.push (2 * SixFamily.top k + 1) (SixFamily.points k)

/-- Proof: `SixFamily.largest`. -/
def claim_maximum : Prop :=
  ∀ k : Nat, (∀ i, 0 ≤ SixFamily.points k i ∧ SixFamily.points k i ≤ SixFamily.top k) ∧
  ∃ i, SixFamily.points k i = SixFamily.top k

/-- Proof: `SixFamily.first_apex`. -/
def claim_first : Prop :=
  SixFamily.points 1 0 = 33

/-- Proof: `SixFamily.fails_at_32`. -/
def claim_one_less : Prop :=
  ¬ SixFamily.Models (SixFamily.push 32 SixModel.label) (SixFamily.cone SixModel.plane)

/-- Proof: `SixFamily.distinct`. -/
def claim_cardinality : Prop :=
  ∀ k : Nat, ∀ i j, SixFamily.points k i = SixFamily.points k j → i = j

/-- Proof: `SixFamily.attained`. -/
def claim_attainment : Prop :=
  ∀ k : Nat,
  ∃ (F : Fin (6+k) → Fin (2+k) → Int) (e : Fin (2+k) → Nat),
    SixFamily.Models (SixFamily.points k) F ∧ SixFamily.Spans F ∧
    SixFamily.Box F e ∧ SixFamily.cost (2+k) e = 4

/-- Proof: `SixFamily.rank_upper`. -/
def claim_rank_bound : Prop :=
  ∀ k : Nat, ∀ (d : Nat) (F : Fin (6+k) → Fin d → Int),
    SixFamily.Models (SixFamily.points k) F → SixFamily.Spans F → d ≤ 2+k

/-- Proof: `SixFamily.cost_lower`. -/
def claim_box_bound : Prop :=
  ∀ k : Nat, ∀ (F : Fin (6+k) → Fin (2+k) → Int) (e : Fin (2+k) → Nat),
    SixFamily.Models (SixFamily.points k) F → SixFamily.Box F e → 4 ≤ SixFamily.cost (2+k) e

/-- Proof: `SixFamily.family`. -/
def claim_family : Prop :=
  ∀ k : Nat,
  (∀ i j, SixFamily.points k i = SixFamily.points k j → i = j) ∧
  (∃ (F : Fin (6+k) → Fin (2+k) → Int) (e : Fin (2+k) → Nat),
    SixFamily.Models (SixFamily.points k) F ∧ SixFamily.Spans F ∧
    SixFamily.Box F e ∧ SixFamily.cost (2+k) e = 4) ∧
  (∀ (d : Nat) (F : Fin (6+k) → Fin d → Int),
    SixFamily.Models (SixFamily.points k) F → SixFamily.Spans F → d ≤ 2+k) ∧
  (∀ (F : Fin (6+k) → Fin (2+k) → Int) (e : Fin (2+k) → Nat),
    SixFamily.Models (SixFamily.points k) F → SixFamily.Box F e → 4 ≤ SixFamily.cost (2+k) e) ∧
  ¬ ∃ (F : Fin (6+k) → Fin (2+k) → Int) (e : Fin (2+k) → Nat),
    SixFamily.Models (SixFamily.points k) F ∧ SixFamily.Box F e ∧
    SixFamily.cost (2+k) e ≤ (6+k)-(2+k)-1

end RefereeStatement

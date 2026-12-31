import TracePaper
import TraceRows
import TraceFan

/-!
# Problem 045 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `ShortTrace.firstShape`. -/
def claim_first_shape : Prop :=
  ∀ (t q : Nat), 2 ≤ t → 0 < q → ∀ C : ShortTrace.Code (t + 1) q,
  C.Nodup → ShortTrace.Repeated C →
  (ShortTrace.Traces C t ↔ ShortTrace.Single C)

/-- Proof: `ShortTrace.firstSuff`. -/
def claim_first_suff : Prop :=
  ∀ (t q : Nat), 2 ≤ t → 0 < q → ∀ C : ShortTrace.Code (t + 1) q,
  C.Nodup → ShortTrace.Single C → ShortTrace.Traces C t

/-- Proof: `ShortTrace.firstMarks`. -/
def claim_first_marks : Prop :=
  ∀ (t q : Nat), 2 ≤ t → 0 < q → ∀ C : ShortTrace.Code (t + 1) q,
  C.Nodup → ShortTrace.Repeated C → ShortTrace.Traces C t → ShortTrace.Single C

/-- Proof: `ShortTrace.secondShape`. -/
def claim_second_shape : Prop :=
  ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ C : ShortTrace.Code (t + 2) q,
  C.Nodup → ShortTrace.Repeated C →
  (ShortTrace.Traces C t ↔ (ShortTrace.Single C ∨ ∃ i, ShortTrace.ConstantAt C i ∧
    ShortTrace.SingleOff C i))

/-- Proof: `ShortTrace.secondSuff`. -/
def claim_second_suff : Prop :=
  ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ C : ShortTrace.Code (t + 2) q,
  C.Nodup → (ShortTrace.Single C ∨ ∃ i, ShortTrace.ConstantAt C i ∧ ShortTrace.SingleOff C i) →
    ShortTrace.Traces C t

/-- Proof: `ShortTrace.secondMarks`. -/
def claim_second_marks : Prop :=
  ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ C : ShortTrace.Code (t + 2) q,
  C.Nodup → ShortTrace.Repeated C → ShortTrace.Traces C t → ShortTrace.TwoMarks C

/-- Proof: `ShortTrace.Counts.repeated_of_long`. -/
def claim_repetition : Prop :=
  ∀ {n q : Nat} {C : ShortTrace.Code n q}, C.Nodup → q < C.length → ShortTrace.Repeated C

/-- Proof: `ShortTrace.Paper.private_hits`. -/
def claim_private_hits : Prop :=
  ∀ (t q : Nat) (C : ShortTrace.Code (t+2) q) (x : ShortTrace.Word (t+2) q)
  (S : List (Fin (t+2))) (P : ShortTrace.Code (t+2) q) (g : ShortTrace.Word (t+2) q),
  C.Nodup → ShortTrace.Repeated C → ShortTrace.TwoMarks C → x ∈ C →
  S.Nodup → P.length + 2 ≤ S.length → (∀ y ∈ P, y ∈ C ∧ y ≠ x) →
  (∀ i ∈ S, ∃ y ∈ P, y i = g i) →
  (∀ y ∈ P, (∃ i ∈ S, y i = g i ∧ ¬ ShortTrace.Mark C y i) →
  ShortTrace.TwoSlots (fun i => i ∈ S ∧ y i = g i) ∧ (∀ i, ShortTrace.Mark C y i → i ∈ S)) →
  (∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ x a = g a ∧ x b = g b) →
  ShortTrace.Defeat C t x

/-- Proof: `ShortTrace.Paper.double`. -/
def claim_double : Prop :=
  ∀ (t q : Nat), 3 ≤ t → 0 < q → ∀ C : ShortTrace.Code (t+2) q,
  C.Nodup → ShortTrace.Repeated C → ShortTrace.Traces C t →
  ∀ x ∈ C, ∀ a b : Fin (t+2), a ≠ b → ShortTrace.Mark C x a → ShortTrace.Mark C x b →
  (∃ y ∈ C, y ≠ x ∧ y a = x a ∧ y b = x b) ∧
  (∀ y ∈ C, ∀ i j, i ≠ a ∧ i ≠ b → j ≠ a ∧ j ≠ b →
  ShortTrace.Mark C y i → ShortTrace.Mark C y j → i = j) ∧
  (∀ y ∈ C, y a = x a ∨ y b = x b) ∧
  (ShortTrace.ConstantAt C a ∨ ShortTrace.ConstantAt C b)

/-- Proof: `ShortTrace.Counts.count`. -/
def claim_retained : Prop :=
  ∀ {n q d : Nat} {C : ShortTrace.Code n q}, C.Nodup → 0 < d →
  ∀ J : List (Fin n), J.Nodup → J.length = d + 1 →
  (∀ x ∈ C, ∀ i ∈ J, ∀ j ∈ J, ShortTrace.Mark C x i → ShortTrace.Mark C x j → i = j) →
  C.length ≤ max q ((q-1) + (q-1) / d)

/-- Proof: `ShortTrace.Counts.attain`. -/
def claim_grouped : Prop :=
  ∀ d q : Nat, 0 < d → 0 < q →
  ∃ B : ShortTrace.Code (d+1) q, B.Nodup ∧ ShortTrace.Single B ∧
  (2 ≤ q → ShortTrace.NoConstant B) ∧ B.length = max q ((q-1) + (q-1) / d)

/-- Proof: `ShortTrace.firstMaximum`. -/
def claim_first_maximum : Prop :=
  ∀ t q : Nat, 2 ≤ t → 0 < q →
  ShortTrace.Optimum (t+1) q t (fun _ => True) (max q ((q-1) + (q-1) / t))

/-- Proof: `ShortTrace.secondMaximum`. -/
def claim_second_maximum : Prop :=
  ∀ t q : Nat, 3 ≤ t → 0 < q →
  ShortTrace.Optimum (t+2) q t (fun _ => True) (max q ((q-1) + (q-1) / t))

/-- Proof: `ShortTrace.noConstantMaximum`. -/
def claim_no_constant_maximum : Prop :=
  ∀ t q : Nat, 3 ≤ t → 2 ≤ q →
  ShortTrace.Optimum (t+2) q t ShortTrace.NoConstant (max q ((q-1) + (q-1) / (t+1)))

/-- Proof: `ShortTrace.Sharp.criterion`. -/
def claim_force_division : Prop :=
  ∀ {t q : Nat}, 3 ≤ t → 2 ≤ q →
  (ShortTrace.Cutoff.Forced t q ↔ 2 ≤ (q-1)/t ∧ (q-1)%t < (q-1)/t)

/-- Proof: `ShortTrace.Paper.remainder`. -/
def claim_force_parts : Prop :=
  ∀ t q k s : Nat, 3 ≤ t → 2 ≤ q → q-1 = t*k+s → s < t →
  (ShortTrace.Cutoff.Forced t q ↔ 2 ≤ k ∧ s < k)

/-- Proof: `ShortTrace.Cutoff.unary`. -/
def claim_unary : Prop :=
  ∀ t : Nat, ShortTrace.Cutoff.Forced t 1

/-- Proof: `ShortTrace.Sharp.beforeLast`. -/
def claim_penultimate : Prop :=
  ∀ {t : Nat}, 3 ≤ t → ShortTrace.Cutoff.Forced t (t^2 - 1)

/-- Proof: `ShortTrace.Sharp.lastException`. -/
def claim_last_exception : Prop :=
  ∀ {t : Nat}, 3 ≤ t → ∃ C : ShortTrace.Code (t+2) (t^2),
  ShortTrace.Cutoff.Largest t C ∧ ShortTrace.NoConstant C ∧ C.length = t^2 + t - 2

/-- Proof: `ShortTrace.Sharp.eventual`. -/
def claim_cutoff : Prop :=
  ∀ {t : Nat}, 3 ≤ t → ∀ B : Nat,
  ((∀ q : Nat, B ≤ q → ShortTrace.Cutoff.Forced t q) ↔ t^2 + 1 ≤ B)

/-- Proof: `ShortTrace.Paper.error_bound`. -/
def claim_error_bound : Prop :=
  ∀ t q : Nat, 0 < t → 0 < q →
  t * ShortTrace.bound t q ≤ (t+1)*q ∧ (t+1)*q ≤ t * ShortTrace.bound t q + 2*t

/-- Proof: `ShortTrace.Paper.rate`. -/
def claim_limit : Prop :=
  ∀ t r q : Nat, 0 < t → 2*r < q →
  t * ShortTrace.bound t q ≤ (t+1)*q ∧ r*((t+1)*q) < r*(t*ShortTrace.bound t q) + t*q

/-- Proof: `ShortTrace.Boundary.at_five`. -/
def claim_table : Prop :=
  (ShortTrace.Boundary.family 2).Nodup ∧ ShortTrace.Defeat (ShortTrace.Boundary.family 2) 3
    ShortTrace.Boundary.x

/-- Proof: `ShortTrace.Boundary.compare`. -/
def claim_table_change : Prop :=
  ShortTrace.Desc (ShortTrace.Boundary.parents 2) (ShortTrace.Boundary.child 2) ∧ ShortTrace.agree
    ShortTrace.Boundary.x (ShortTrace.Boundary.child 2) = 2 ∧
  (∀ y ∈ ShortTrace.Boundary.parents 2, ShortTrace.agree y (ShortTrace.Boundary.child 2) = 2) ∧
  (ShortTrace.Boundary.family 1).Nodup ∧ ShortTrace.Mark (ShortTrace.Boundary.family 1)
    (ShortTrace.Boundary.w 1) 2 ∧
  ShortTrace.Desc (ShortTrace.Boundary.parents 1) (ShortTrace.Boundary.child 1) ∧ ShortTrace.agree
    ShortTrace.Boundary.x (ShortTrace.Boundary.child 1) = 2 ∧
  ShortTrace.agree ShortTrace.Boundary.u (ShortTrace.Boundary.child 1) = 3 ∧ ShortTrace.agree
    ShortTrace.Boundary.v (ShortTrace.Boundary.child 1) = 3 ∧ ShortTrace.agree
    (ShortTrace.Boundary.w 1) (ShortTrace.Boundary.child 1) = 2

/-- Proof: `ShortTrace.ShapeCases.tie`. -/
def claim_weak_tie : Prop :=
  ShortTrace.ShapeCases.Weak (ShortTrace.ShapeCases.book 1) ∧ ShortTrace.Desc
    (ShortTrace.ShapeCases.team 1) ShortTrace.ShapeCases.z ∧ ShortTrace.agree
    ShortTrace.ShapeCases.x ShortTrace.ShapeCases.z = 2 ∧
  (∀ y ∈ ShortTrace.ShapeCases.team 1, ShortTrace.agree y ShortTrace.ShapeCases.z = 2) ∧ ¬
    ShortTrace.Traces (ShortTrace.ShapeCases.book 1) 3

/-- Proof: `ShortTrace.Letters.baseline`. -/
def claim_baseline : Prop :=
  (ShortTrace.Letters.book 9).Nodup ∧ (ShortTrace.Letters.book 9).length = 12 ∧ ShortTrace.Repeated
    (ShortTrace.Letters.book 9) ∧
  ShortTrace.ConstantAt (ShortTrace.Letters.book 9) 0 ∧ ShortTrace.Traces (ShortTrace.Letters.book
    9) 3 ∧ ShortTrace.Desc (ShortTrace.Letters.party 9) ShortTrace.Letters.child ∧
  ShortTrace.agree ShortTrace.Letters.x ShortTrace.Letters.child = 2 ∧ ShortTrace.agree
    (ShortTrace.Letters.head 9) ShortTrace.Letters.child = 3

/-- Proof: `ShortTrace.Letters.changed`. -/
def claim_changed : Prop :=
  (ShortTrace.Letters.book 0).Nodup ∧ ShortTrace.Repeated (ShortTrace.Letters.book 0) ∧
    ShortTrace.NoConstant (ShortTrace.Letters.book 0) ∧
  ShortTrace.TwoMarks (ShortTrace.Letters.book 0) ∧ ShortTrace.Desc (ShortTrace.Letters.party 0)
    ShortTrace.Letters.child ∧ ShortTrace.agree ShortTrace.Letters.x ShortTrace.Letters.child = 2 ∧
  (∀ y ∈ ShortTrace.Letters.party 0, ShortTrace.agree y ShortTrace.Letters.child = 2) ∧ ¬
    ShortTrace.Traces (ShortTrace.Letters.book 0) 3

/-- Proof: `ShortTrace.Letters.injective_success`. -/
def claim_fan : Prop :=
  ShortTrace.Letters.fan.Nodup ∧ (∀ y ∈ ShortTrace.Letters.fan, ¬ ShortTrace.Mark
    ShortTrace.Letters.fan y 4) ∧
  ¬ (ShortTrace.Single ShortTrace.Letters.fan ∨ ∃ i, ShortTrace.ConstantAt ShortTrace.Letters.fan i
    ∧ ShortTrace.SingleOff ShortTrace.Letters.fan i) ∧ ShortTrace.Traces ShortTrace.Letters.fan 3

/-- Proof: `ShortTrace.Letters.injective_failure`. -/
def claim_mixed : Prop :=
  ShortTrace.Letters.mixed.Nodup ∧ (∀ y ∈ ShortTrace.Letters.mixed, ¬ ShortTrace.Mark
    ShortTrace.Letters.mixed y 4) ∧
  ShortTrace.Desc ShortTrace.Letters.team ShortTrace.Letters.w ∧ ShortTrace.agree
    ShortTrace.Letters.a ShortTrace.Letters.w = 4 ∧ ShortTrace.agree ShortTrace.Letters.b
    ShortTrace.Letters.w = 3 ∧ ShortTrace.agree ShortTrace.Letters.c ShortTrace.Letters.w = 2 ∧ ¬
    ShortTrace.Traces ShortTrace.Letters.mixed 3

/-- Proof: `ShortTrace.Rows.at_nine`. -/
def claim_nine : Prop :=
  ShortTrace.Cutoff.Largest 3 ShortTrace.Rows.nine ∧ ShortTrace.NoConstant ShortTrace.Rows.nine ∧
    ShortTrace.Rows.nine.length = 10

/-- Proof: `ShortTrace.Rows.at_ten`. -/
def claim_ten : Prop :=
  ShortTrace.Rows.ten.Nodup ∧ ShortTrace.NoConstant ShortTrace.Rows.ten ∧ ShortTrace.Traces
    ShortTrace.Rows.ten 3 ∧ ShortTrace.Rows.ten.length = 11 ∧
  (∀ B : ShortTrace.Code 5 10, B.Nodup → ShortTrace.Traces B 3 → ShortTrace.NoConstant B → B.length
    ≤ ShortTrace.Rows.ten.length) ∧
  ShortTrace.Cutoff.Largest 3 (ShortTrace.Letters.book 9) ∧ (ShortTrace.Letters.book 9).length = 12

/-- Proof: `ShortTrace.Ternary.agreement`. -/
def claim_ternary_agreement : Prop :=
  ∀ x ∈ ShortTrace.Ternary.plane, ∀ y ∈ ShortTrace.Ternary.plane, x ≠ y → ShortTrace.agree x y = 1

/-- Proof: `ShortTrace.Ternary.example_at_two`. -/
def claim_ternary : Prop :=
  ShortTrace.Ternary.plane.Nodup ∧ ShortTrace.Ternary.plane.length = 9 ∧ ShortTrace.Traces
    ShortTrace.Ternary.plane 2 ∧ ShortTrace.Repeated ShortTrace.Ternary.plane ∧
  ShortTrace.NoConstant ShortTrace.Ternary.plane ∧ (∀ x ∈ ShortTrace.Ternary.plane, ∀ i,
    ShortTrace.Mark ShortTrace.Ternary.plane x i) ∧ ¬ ShortTrace.Single ShortTrace.Ternary.plane ∧
    ShortTrace.bound 2 3 = 3

/-- Proof: `ShortTrace.Ternary.fails_three`. -/
def claim_ternary_three : Prop :=
  ¬ ShortTrace.Traces ShortTrace.Ternary.plane 3

/-- Proof: `ShortTrace.Fan.all_sizes`. -/
def claim_fan_all : Prop :=
  ∀ q t : Nat, 2 ≤ q → ∀ a : Fin q,
  (ShortTrace.Fan.code a).Nodup ∧ (ShortTrace.Fan.code a).length = q ∧
  (∀ x ∈ ShortTrace.Fan.code a, ∀ i, ShortTrace.Mark (ShortTrace.Fan.code a) x i ↔ i ≠ 4) ∧
  ShortTrace.Traces (ShortTrace.Fan.code a) t

end RefereeStatement

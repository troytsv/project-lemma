import Paper047

/-!
# Problem 047 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Paper047.link`. -/
def claim_link : Prop :=
  ∀ {α : Type} [DecidableEq α] (E : SparsePacking.Rows α) (x : α) {I : List α}, x ∉ I →
  SparsePacking.degree (SparsePacking.link x E) I = SparsePacking.degree E (x :: I)

/-- Proof: `Paper047.inherit`. -/
def claim_inherit : Prop :=
  ∀ {α : Type} [DecidableEq α] {n : Nat} {E : SparsePacking.Rows α}, SparsePacking.Uniform (n+1) E →
  SparsePacking.Divisible (n+1) E → ∀ x : α, SparsePacking.Uniform n (SparsePacking.link x E) ∧
    SparsePacking.Divisible n (SparsePacking.link x E)

/-- Proof: `Paper047.count`. -/
def claim_count : Prop :=
  ∀ {α : Type} [DecidableEq α] (E : SparsePacking.Rows α) (F : List α) (k : Nat),
  (∀ x ∈ F, k ≤ SparsePacking.degree E [x]) → SparsePacking.degree E F = 0 →
  F.length * k ≤ (F.length - 1) * SparsePacking.degree E []

/-- Proof: `Paper047.hole`. -/
def claim_hole : Prop :=
  ∀ {α : Type} [DecidableEq α] (t : Nat) (E : SparsePacking.Rows α) (F : List α),
  SparsePacking.Uniform t E → SparsePacking.Divisible t E → F.Nodup → F.length = t →
  SparsePacking.Rim E F → SparsePacking.degree E F = 0 → (t+1)*t ≤ SparsePacking.degree E []

/-- Proof: `Paper047.opposite`. -/
def claim_opposite : Prop :=
  ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α} {F : List α},
  SparsePacking.Profile t m E → m < t → F.Nodup → F.length = t → SparsePacking.Rim E F → 0 <
    SparsePacking.degree E F

/-- Proof: `Paper047.extraction`. -/
def claim_extraction : Prop :=
  ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α}, SparsePacking.Profile t m E →
    0 < m → m < t →
  ∃ B, SparsePacking.Column t E B

/-- Proof: `Paper047.criterion`. -/
def claim_criterion : Prop :=
  ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α}, SparsePacking.Profile t m E →
    m < t →
  ((∃ B, SparsePacking.Column t E B) ↔ 0 < m)

/-- Proof: `Paper047.subtract`. -/
def claim_subtract : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat} {E : SparsePacking.Rows α} {B : List α},
    SparsePacking.Uniform t E → SparsePacking.Column t E B →
  ∃ F : SparsePacking.Rows α, SparsePacking.Uniform t F ∧ ∀ I : List α, I.Nodup → I.length ≤ t →
  SparsePacking.degree E I = SparsePacking.degree F I + (if I ⊆ B then t+1-I.length else 0)

/-- Proof: `Paper047.decomposition`. -/
def claim_decomposition : Prop :=
  ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α}, SparsePacking.Profile t m E →
    m < t →
  ∃ L, SparsePacking.Realizes t m E L

/-- Proof: `Paper047.capacities`. -/
def claim_capacities : Prop :=
  ∀ {α : Type} [DecidableEq α] {t m : Nat} {D : SparsePacking.Rows α} {old : List (List α)},
  SparsePacking.Profile t (old.length + m) D → (∀ B ∈ old, B.Nodup ∧ B.length = t+1) →
  (∀ T : List α, T.Nodup → T.length = t → SparsePacking.packingLoad old T ≤ SparsePacking.degree D
    T) →
  m < t → ∃ added : List (List α), added.length = m ∧
  SparsePacking.Realizes t (old.length + m) D (old ++ added)

/-- Proof: `Paper047.packing`. -/
def claim_packing : Prop :=
  ∀ {α : Type} [DecidableEq α] {t m : Nat} {D : SparsePacking.Rows α} {old : List (List α)},
  SparsePacking.Uniform t D → SparsePacking.Divisible t D →
  (∀ T : List α, T.Nodup → T.length = t → SparsePacking.degree D T = 1) →
  SparsePacking.degree D [] = (t+1)*(old.length + m) → (∀ B ∈ old, B.Nodup ∧ B.length = t+1) →
  (∀ T : List α, T.Nodup → T.length = t → SparsePacking.packingLoad old T ≤ 1) → m < t →
  ∃ added : List (List α), added.length = m ∧ (old ++ added).length = old.length + m ∧
  (∀ B ∈ old ++ added, B.Nodup ∧ B.length = t+1) ∧
  ∀ T : List α, T.Nodup → T.length = t → SparsePacking.packingLoad (old ++ added) T = 1

/-- Proof: `Paper047.profile`. -/
def claim_profile : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat} (L : List (List α)),
  (∀ B ∈ L, B.Nodup ∧ B.length = t+1) →
  ∃ D : SparsePacking.Rows α, SparsePacking.Profile t L.length D ∧
  ∀ T : List α, T.Nodup → T.length = t → SparsePacking.degree D T = SparsePacking.packingLoad L T

/-- Proof: `Paper047.signed`. -/
def claim_signed : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat} {X : List α} {L : List (List α)},
  X.Nodup → X.length = t+1 → L.length = t+1 →
  (∀ B ∈ L, B.Nodup ∧ B.length = t+1) →
  (∀ x ∈ X, 0 < SparsePacking.packingLoad L (X.erase x)) →
  ∃ E : SparsePacking.Rows α, SparsePacking.Profile t t E ∧ ∀ T : List α, T.Nodup → T.length = t →
  SparsePacking.degree E T + (if T ⊆ X then 1 else 0) = SparsePacking.packingLoad L T

/-- Proof: `Paper047.boundary`. -/
def claim_boundary : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat}, 2 ≤ t → ∀ {X : List α} {f : α → α},
  X.Nodup → X.length = t+1 → (∀ x ∈ X, f x ∉ X) →
  (∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) →
  let L := X.map (fun x => f x :: X.erase x);
  ∃ E : SparsePacking.Rows α, SparsePacking.Profile t t E ∧
  (∀ T : List α, T.Nodup → T.length = t → SparsePacking.degree E T ≤ 1) ∧
  (∀ T : List α, T.Nodup → T.length = t →
  SparsePacking.degree E T + (if T ⊆ X then 1 else 0) = SparsePacking.packingLoad L T) ∧
  (¬ ∃ B, SparsePacking.Column t E B) ∧ (¬ ∃ P, SparsePacking.Realizes t t E P)

/-- Proof: `Paper047.failure`. -/
def claim_failure : Prop :=
  ∀ {t : Nat}, 2 ≤ t →
  ∃ E : SparsePacking.Rows Nat, SparsePacking.Profile t t E ∧
  (∀ T : List Nat, T.Nodup → T.length = t → SparsePacking.degree E T ≤ 1) ∧
  (¬ ∃ B, SparsePacking.Column t E B) ∧ (¬ ∃ P, SparsePacking.Realizes t t E P)

/-- Proof: `Paper047.upper`. -/
def claim_upper : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat}, 0 < t → ∀ {L P : List (List α)},
  SparsePacking.IsSystem t L → SparsePacking.Stuck t P → P.length + t ≤ L.length

/-- Proof: `Paper047.exchange`. -/
def claim_exchange : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat}, 2 ≤ t → ∀ {L : List (List α)},
  SparsePacking.IsSystem t L → ∀ {X : List α}, X.Nodup → X.length = t+1 →
  (∀ A ∈ L, ¬ X ⊆ A) → ∃ P : List (List α), SparsePacking.Stuck t P ∧ P.length + t = L.length ∧ X ∈
    P

/-- Proof: `Paper047.existence`. -/
def claim_existence : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat} {L : List (List α)}, SparsePacking.IsSystem t L → ∀ {W :
    List α}, W.Nodup →
  t+2 ≤ W.length → ∃ X : List α, X.Nodup ∧ X.length = t+1 ∧ (∀ A ∈ L, ¬ X ⊆ A)

/-- Proof: `Paper047.largest`. -/
def claim_largest : Prop :=
  ∀ {α : Type} [DecidableEq α] {t : Nat}, 2 ≤ t → ∀ {L : List (List α)}, SparsePacking.IsSystem t L
    →
  ∀ {W : List α}, W.Nodup → t+2 ≤ W.length →
  (∃ P : List (List α), SparsePacking.Stuck t P ∧ P.length + t = L.length) ∧
  ∀ Q : List (List α), SparsePacking.Stuck t Q → Q.length + t ≤ L.length

/-- Proof: `Paper047.six`. -/
def claim_six : Prop :=
  ∃ added : List (List SparsePacking.PackingClient.Point), added.length = 1 ∧
  (SparsePacking.PackingClient.six ++ added).length = 7 ∧
  (∀ B ∈ SparsePacking.PackingClient.six ++ added, B.Nodup ∧ B.length = 3) ∧
  ∀ T : List SparsePacking.PackingClient.Point, T.Nodup → T.length = 2 →
  SparsePacking.packingLoad (SparsePacking.PackingClient.six ++ added) T = 1

/-- Proof: `Paper047.fill`. -/
def claim_fill : Prop :=
  SparsePacking.Realizes 2 7 SparsePacking.PackingClient.table (SparsePacking.PackingClient.six ++
  [[SparsePacking.PackingClient.Point.d, SparsePacking.PackingClient.Point.e,
    SparsePacking.PackingClient.Point.c]])

/-- Proof: `Paper047.reversed`. -/
def claim_reversed : Prop :=
  (SparsePacking.PackingClient.five ++
    [[SparsePacking.PackingClient.Point.g,SparsePacking.PackingClient.Point.d,SparsePacking.PackingClient.Point.a]]).length
    = SparsePacking.PackingClient.six.length ∧
  (∀ B ∈ SparsePacking.PackingClient.five ++
    [[SparsePacking.PackingClient.Point.g,SparsePacking.PackingClient.Point.d,SparsePacking.PackingClient.Point.a]],
  B.Nodup ∧ B.length = 3) ∧
  SparsePacking.packingLoad (SparsePacking.PackingClient.five ++
    [[SparsePacking.PackingClient.Point.g,SparsePacking.PackingClient.Point.d,SparsePacking.PackingClient.Point.a]])
  [SparsePacking.PackingClient.Point.a,SparsePacking.PackingClient.Point.g] = 2

/-- Proof: `Paper047.five`. -/
def claim_five : Prop :=
  ¬ ∃ added : List (List SparsePacking.PackingClient.Point), added.length = 2 ∧
  (∀ B ∈ SparsePacking.PackingClient.five ++ added, B.Nodup ∧ B.length = 3) ∧
  ∀ T : List SparsePacking.PackingClient.Point, T.Nodup → T.length = 2 →
  SparsePacking.packingLoad (SparsePacking.PackingClient.five ++ added) T = 1

end RefereeStatement

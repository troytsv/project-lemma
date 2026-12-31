import Extremes
import PackingClient

/-!
Statements on small types for the paper audit. The general theorems are
universe-polymorphic and use arbitrary labels with decidable equality.
-/
namespace Paper047

theorem link :
    ∀ {α : Type} [DecidableEq α] (E : SparsePacking.Rows α) (x : α) {I : List α}, x ∉ I →
    SparsePacking.degree (SparsePacking.link x E) I = SparsePacking.degree E (x :: I) :=
  @SparsePacking.degree_link

theorem inherit :
    ∀ {α : Type} [DecidableEq α] {n : Nat} {E : SparsePacking.Rows α}, SparsePacking.Uniform (n+1) E →
    SparsePacking.Divisible (n+1) E → ∀ x : α, SparsePacking.Uniform n (SparsePacking.link x E) ∧ SparsePacking.Divisible n (SparsePacking.link x E) :=
  @SparsePacking.link_rules

theorem count :
    ∀ {α : Type} [DecidableEq α] (E : SparsePacking.Rows α) (F : List α) (k : Nat),
    (∀ x ∈ F, k ≤ SparsePacking.degree E [x]) → SparsePacking.degree E F = 0 →
    F.length * k ≤ (F.length - 1) * SparsePacking.degree E [] :=
  @SparsePacking.missing_capacity

theorem hole :
    ∀ {α : Type} [DecidableEq α] (t : Nat) (E : SparsePacking.Rows α) (F : List α),
    SparsePacking.Uniform t E → SparsePacking.Divisible t E → F.Nodup → F.length = t →
    SparsePacking.Rim E F → SparsePacking.degree E F = 0 → (t+1)*t ≤ SparsePacking.degree E [] :=
  @SparsePacking.missing_face

theorem opposite :
    ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α} {F : List α},
    SparsePacking.Profile t m E → m < t → F.Nodup → F.length = t → SparsePacking.Rim E F → 0 < SparsePacking.degree E F :=
  @SparsePacking.force_face

theorem extraction :
    ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α}, SparsePacking.Profile t m E → 0 < m → m < t →
    ∃ B, SparsePacking.Column t E B :=
  @SparsePacking.one_column

theorem criterion :
    ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α}, SparsePacking.Profile t m E → m < t →
    ((∃ B, SparsePacking.Column t E B) ↔ 0 < m) :=
  @SparsePacking.column_iff_positive

theorem subtract :
    ∀ {α : Type} [DecidableEq α] {t : Nat} {E : SparsePacking.Rows α} {B : List α}, SparsePacking.Uniform t E → SparsePacking.Column t E B →
    ∃ F : SparsePacking.Rows α, SparsePacking.Uniform t F ∧ ∀ I : List α, I.Nodup → I.length ≤ t →
    SparsePacking.degree E I = SparsePacking.degree F I + (if I ⊆ B then t+1-I.length else 0) :=
  @SparsePacking.take_column

theorem decomposition :
    ∀ {α : Type} [DecidableEq α] {t m : Nat} {E : SparsePacking.Rows α}, SparsePacking.Profile t m E → m < t →
    ∃ L, SparsePacking.Realizes t m E L :=
  @SparsePacking.decompose

theorem capacities :
    ∀ {α : Type} [DecidableEq α] {t m : Nat} {D : SparsePacking.Rows α} {old : List (List α)},
    SparsePacking.Profile t (old.length + m) D → (∀ B ∈ old, B.Nodup ∧ B.length = t+1) →
    (∀ T : List α, T.Nodup → T.length = t → SparsePacking.packingLoad old T ≤ SparsePacking.degree D T) →
    m < t → ∃ added : List (List α), added.length = m ∧
    SparsePacking.Realizes t (old.length + m) D (old ++ added) :=
  @SparsePacking.complete_prescribed

theorem packing :
    ∀ {α : Type} [DecidableEq α] {t m : Nat} {D : SparsePacking.Rows α} {old : List (List α)},
    SparsePacking.Uniform t D → SparsePacking.Divisible t D →
    (∀ T : List α, T.Nodup → T.length = t → SparsePacking.degree D T = 1) →
    SparsePacking.degree D [] = (t+1)*(old.length + m) → (∀ B ∈ old, B.Nodup ∧ B.length = t+1) →
    (∀ T : List α, T.Nodup → T.length = t → SparsePacking.packingLoad old T ≤ 1) → m < t →
    ∃ added : List (List α), added.length = m ∧ (old ++ added).length = old.length + m ∧
    (∀ B ∈ old ++ added, B.Nodup ∧ B.length = t+1) ∧
    ∀ T : List α, T.Nodup → T.length = t → SparsePacking.packingLoad (old ++ added) T = 1 :=
  @SparsePacking.complete_packing

theorem profile :
    ∀ {α : Type} [DecidableEq α] {t : Nat} (L : List (List α)),
    (∀ B ∈ L, B.Nodup ∧ B.length = t+1) →
    ∃ D : SparsePacking.Rows α, SparsePacking.Profile t L.length D ∧
    ∀ T : List α, T.Nodup → T.length = t → SparsePacking.degree D T = SparsePacking.packingLoad L T :=
  @SparsePacking.table_of_blocks

theorem signed :
    ∀ {α : Type} [DecidableEq α] {t : Nat} {X : List α} {L : List (List α)},
    X.Nodup → X.length = t+1 → L.length = t+1 →
    (∀ B ∈ L, B.Nodup ∧ B.length = t+1) →
    (∀ x ∈ X, 0 < SparsePacking.packingLoad L (X.erase x)) →
    ∃ E : SparsePacking.Rows α, SparsePacking.Profile t t E ∧ ∀ T : List α, T.Nodup → T.length = t →
    SparsePacking.degree E T + (if T ⊆ X then 1 else 0) = SparsePacking.packingLoad L T :=
  @SparsePacking.exchange_table

theorem boundary :
    ∀ {α : Type} [DecidableEq α] {t : Nat}, 2 ≤ t → ∀ {X : List α} {f : α → α},
    X.Nodup → X.length = t+1 → (∀ x ∈ X, f x ∉ X) →
    (∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y) →
    let L := X.map (fun x => f x :: X.erase x);
    ∃ E : SparsePacking.Rows α, SparsePacking.Profile t t E ∧
    (∀ T : List α, T.Nodup → T.length = t → SparsePacking.degree E T ≤ 1) ∧
    (∀ T : List α, T.Nodup → T.length = t →
    SparsePacking.degree E T + (if T ⊆ X then 1 else 0) = SparsePacking.packingLoad L T) ∧
    (¬ ∃ B, SparsePacking.Column t E B) ∧ (¬ ∃ P, SparsePacking.Realizes t t E P) :=
  @SparsePacking.simple_boundary

theorem failure :
    ∀ {t : Nat}, 2 ≤ t →
    ∃ E : SparsePacking.Rows Nat, SparsePacking.Profile t t E ∧
    (∀ T : List Nat, T.Nodup → T.length = t → SparsePacking.degree E T ≤ 1) ∧
    (¬ ∃ B, SparsePacking.Column t E B) ∧ (¬ ∃ P, SparsePacking.Realizes t t E P) :=
  @SparsePacking.first_failure

theorem upper :
    ∀ {α : Type} [DecidableEq α] {t : Nat}, 0 < t → ∀ {L P : List (List α)},
    SparsePacking.IsSystem t L → SparsePacking.Stuck t P → P.length + t ≤ L.length :=
  @SparsePacking.shortfall

theorem exchange :
    ∀ {α : Type} [DecidableEq α] {t : Nat}, 2 ≤ t → ∀ {L : List (List α)},
    SparsePacking.IsSystem t L → ∀ {X : List α}, X.Nodup → X.length = t+1 →
    (∀ A ∈ L, ¬ X ⊆ A) → ∃ P : List (List α), SparsePacking.Stuck t P ∧ P.length + t = L.length ∧ X ∈ P :=
  @SparsePacking.exchange_nonblock

theorem existence :
    ∀ {α : Type} [DecidableEq α] {t : Nat} {L : List (List α)}, SparsePacking.IsSystem t L → ∀ {W : List α}, W.Nodup →
    t+2 ≤ W.length → ∃ X : List α, X.Nodup ∧ X.length = t+1 ∧ (∀ A ∈ L, ¬ X ⊆ A) :=
  @SparsePacking.nonblock

theorem largest :
    ∀ {α : Type} [DecidableEq α] {t : Nat}, 2 ≤ t → ∀ {L : List (List α)}, SparsePacking.IsSystem t L →
    ∀ {W : List α}, W.Nodup → t+2 ≤ W.length →
    (∃ P : List (List α), SparsePacking.Stuck t P ∧ P.length + t = L.length) ∧
    ∀ Q : List (List α), SparsePacking.Stuck t Q → Q.length + t ≤ L.length :=
  @SparsePacking.largest_stuck

theorem six :
    ∃ added : List (List SparsePacking.PackingClient.Point), added.length = 1 ∧
    (SparsePacking.PackingClient.six ++ added).length = 7 ∧
    (∀ B ∈ SparsePacking.PackingClient.six ++ added, B.Nodup ∧ B.length = 3) ∧
    ∀ T : List SparsePacking.PackingClient.Point, T.Nodup → T.length = 2 →
    SparsePacking.packingLoad (SparsePacking.PackingClient.six ++ added) T = 1 :=
  @SparsePacking.PackingClient.add_one

theorem fill :
    SparsePacking.Realizes 2 7 SparsePacking.PackingClient.table (SparsePacking.PackingClient.six ++
    [[SparsePacking.PackingClient.Point.d, SparsePacking.PackingClient.Point.e, SparsePacking.PackingClient.Point.c]]) :=
  @SparsePacking.PackingClient.literal_fill

theorem reversed :
    (SparsePacking.PackingClient.five ++ [[SparsePacking.PackingClient.Point.g,SparsePacking.PackingClient.Point.d,SparsePacking.PackingClient.Point.a]]).length = SparsePacking.PackingClient.six.length ∧
    (∀ B ∈ SparsePacking.PackingClient.five ++ [[SparsePacking.PackingClient.Point.g,SparsePacking.PackingClient.Point.d,SparsePacking.PackingClient.Point.a]],
    B.Nodup ∧ B.length = 3) ∧
    SparsePacking.packingLoad (SparsePacking.PackingClient.five ++ [[SparsePacking.PackingClient.Point.g,SparsePacking.PackingClient.Point.d,SparsePacking.PackingClient.Point.a]])
    [SparsePacking.PackingClient.Point.a,SparsePacking.PackingClient.Point.g] = 2 :=
  @SparsePacking.PackingClient.reversed_repeat

theorem five :
    ¬ ∃ added : List (List SparsePacking.PackingClient.Point), added.length = 2 ∧
    (∀ B ∈ SparsePacking.PackingClient.five ++ added, B.Nodup ∧ B.length = 3) ∧
    ∀ T : List SparsePacking.PackingClient.Point, T.Nodup → T.length = 2 →
    SparsePacking.packingLoad (SparsePacking.PackingClient.five ++ added) T = 1 :=
  @SparsePacking.PackingClient.equality_fails

end Paper047

import Paper049

/-!
# Problem 049 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Paper049.for_short_leave`. -/
def claim_short_leave : Prop :=
  ∀ {α : Type} [DecidableEq α] (V : Finset α) (t k m : ℕ) (E : Finset (Finset α)),
    t < k → m < t →
    (∀ T ∈ E, T ⊆ V ∧ T.card = t) →
    E.card = m * Nat.choose k t →
    (∀ I : Finset α, I ⊆ V → 1 ≤ I.card → I.card ≤ m →
      Nat.choose (k - I.card) (t - I.card) ∣ (E.filter fun T => I ⊆ T).card) →
    ∃! F : Finset (Finset α), F.card = m ∧ (∀ B ∈ F, B ⊆ V ∧ B.card = k) ∧
      ∀ T : Finset α, T ⊆ V → T.card = t →
        (F.filter fun B => T ⊆ B).card = if T ∈ E then 1 else 0

/-- Proof: `Paper049.for_short_ranks`. -/
def claim_short_ranks : Prop :=
  ∀ {α : Type} [DecidableEq α] {V : Finset α} {t k m : ℕ} {P : Finset (Finset α)},
    t < k → m < t → P ⊆ V.powersetCard k →
    (∀ T ∈ V.powersetCard t, (P.filter fun B => T ⊆ B).card ≤ 1) →
    (P.card + m) * Nat.choose k t = Nat.choose V.card t →
    (∀ i : ℕ, 1 ≤ i → i ≤ m →
      Nat.choose (k - i) (t - i) ∣ Nat.choose (V.card - i) (t - i)) →
    ∃! D : Finset (Finset α), P ⊆ D ∧ D ⊆ V.powersetCard k ∧
      ∀ T ∈ V.powersetCard t, (D.filter fun B => T ⊆ B).card = 1

/-- Proof: `Paper049.for_short_packing`. -/
def claim_short_packing : Prop :=
  ∀ {α : Type} [DecidableEq α] (V : Finset α) (t k m : ℕ) (P : Finset (Finset α)),
    t < k → m < t →
    (∀ i : ℕ, i < t → Nat.choose (k - i) (t - i) ∣ Nat.choose (V.card - i) (t - i)) →
    P ⊆ V.powersetCard k →
    (∀ T ∈ V.powersetCard t, (P.filter fun B => T ⊆ B).card ≤ 1) →
    P.card + m = Nat.choose V.card t / Nat.choose k t →
    (∃! D : Finset (Finset α), P ⊆ D ∧ D ⊆ V.powersetCard k ∧
      ∀ T ∈ V.powersetCard t, (D.filter fun B => T ⊆ B).card = 1) ∧
    ∀ D : Finset (Finset α), (P ⊆ D ∧ D ⊆ V.powersetCard k ∧
      ∀ T ∈ V.powersetCard t, (D.filter fun B => T ⊆ B).card = 1) →
      (D \ P).card = m

/-- Proof: `Paper049.for_leave_pairs`. -/
def claim_leave_pairs : Prop :=
  ∀ {α : Type} [DecidableEq α] (V : Finset α) (t k : ℕ) (E : Finset (Finset α)),
    2 ≤ t → t < k →
    (∀ T ∈ E, T ⊆ V ∧ T.card = t) →
    E.card = t * Nat.choose k t →
    (∀ I : Finset α, I ⊆ V → 1 ≤ I.card → I.card < t →
      Nat.choose (k - I.card) (t - I.card) ∣ (E.filter fun T => I ⊆ T).card) →
    ((∃! C : Finset (Finset α), C.card = t ∧ (∀ B ∈ C, B ⊆ V ∧ B.card = k) ∧
      ∀ T : Finset α, T ⊆ V → T.card = t →
        (C.filter fun B => T ⊆ B).card = if T ∈ E then 1 else 0) ↔
    ∀ I : Finset α, I ⊆ V → I.card = t - 2 →
      (E.filter fun T => I ⊆ T).card = 2 * Nat.choose (k - (t - 2)) 2 →
      ∃ F : Finset (Finset α), F.card = 2 ∧ (∀ B ∈ F, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
        ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
          (F.filter fun B => J ⊆ B).card = if I ∪ J ∈ E then 1 else 0)

/-- Proof: `Paper049.for_packing_pairs`. -/
def claim_packing_pairs : Prop :=
  ∀ {α : Type} [DecidableEq α] (V : Finset α) (t k : ℕ) (P : Finset (Finset α)),
    2 ≤ t → t < k →
    (∀ i : ℕ, i < t → Nat.choose (k - i) (t - i) ∣ Nat.choose (V.card - i) (t - i)) →
    P ⊆ V.powersetCard k →
    (∀ T ∈ V.powersetCard t, (P.filter fun B => T ⊆ B).card ≤ 1) →
    P.card + t = Nat.choose V.card t / Nat.choose k t →
    ((∃ D : Finset (Finset α), P ⊆ D ∧ D ⊆ V.powersetCard k ∧
      ∀ T ∈ V.powersetCard t, (D.filter fun B => T ⊆ B).card = 1) ↔
      ∀ I : Finset α, I ⊆ V → I.card = t - 2 →
        ((P.filter fun B => I ⊆ B).card + 2) * Nat.choose (k - I.card) 2 =
          Nat.choose (V.card - I.card) 2 →
        ∃ F : Finset (Finset α), F.card = 2 ∧ (∀ B ∈ F, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
          ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
            (F.filter fun B => J ⊆ B).card =
              if (P.filter fun B => I ∪ J ⊆ B).card = 0 then 1 else 0) ∧
    ((∃! D, SimpleLeave.Retains V t k P D) ↔ SimpleLeave.PairRepairs V t k P) ∧
    ∀ D, SimpleLeave.Retains V t k P D → (D \ P).card = t

/-- Proof: `Paper049.for_packing_path`. -/
def claim_packing_path : Prop :=
  ∀ {α : Type} [DecidableEq α] (V : Finset α) (r k : ℕ) (P : Finset (Finset α)),
    r + 2 < k → P ⊆ V.powersetCard k →
    (∀ T ∈ V.powersetCard (r + 2), (P.filter fun B => T ⊆ B).card ≤ 1) →
    (P.card + (r + 2)) * Nat.choose k (r + 2) = Nat.choose V.card (r + 2) →
    (∀ i : ℕ, 1 ≤ i → i < r + 2 →
      Nat.choose (k - i) (r + 2 - i) ∣ Nat.choose (V.card - i) (r + 2 - i)) →
    ∀ b : Bool,
      SimpleLeave.follows V r ∅ k
        ((V.powersetCard (r + 2)).filter fun T => (P.filter fun B => T ⊆ B).card = 0) b ↔
      (b = true ↔ ∃ D : Finset (Finset α), P ⊆ D ∧ D ⊆ V.powersetCard k ∧
        ∀ T ∈ V.powersetCard (r + 2), (D.filter fun B => T ⊆ B).card = 1)

/-- Proof: `Paper049.for_recovery`. -/
def claim_recovery : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
      {E C : Finset (Finset α)},
    SimpleLeave.Solves V A k t m E C → t ≤ k → m ≤ t →
    C = (SimpleLeave.faces V A k).filter fun B => SimpleLeave.faces B A t ⊆ E

/-- Proof: `Paper049.for_uniqueness`. -/
def claim_uniqueness : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
      {E C : Finset (Finset α)},
    t ≤ k → m ≤ t → ∀ {D : Finset (Finset α)},
      SimpleLeave.Solves V A k t m E C → SimpleLeave.Solves V A k t m E D → C = D

/-- Proof: `Paper049.for_forced`. -/
def claim_forced : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A B : Finset α} {k t m : ℕ}
      {E C : Finset (Finset α)},
    SimpleLeave.Solves V A k t m E C → t ≤ k → m ≤ t → B ∈ SimpleLeave.faces V A k →
    SimpleLeave.faces B A t ⊆ E → B ∈ C

/-- Proof: `Paper049.for_agreement`. -/
def claim_agreement : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A B : Finset α} {x y : α} {k t : ℕ}
      {E X Y : Finset (Finset α)},
    t ≤ k → SimpleLeave.Pencil V A k t E x X → SimpleLeave.Pencil V A k t E y Y →
    B ∈ X → y ∈ B → B ∈ Y

/-- Proof: `Paper049.for_saturation`. -/
def claim_saturation : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
      {E C : Finset (Finset α)},
    C ⊆ SimpleLeave.faces V A (k + 1) → C.card = m → E ⊆ SimpleLeave.faces V A (t + 1) →
    E.card = m * Nat.choose (k + 1) (t + 1) →
    (∀ x ∈ V \ A, (SimpleLeave.star C x).card * Nat.choose k t ≤ (SimpleLeave.star E x).card) →
    ∀ x ∈ V \ A, (SimpleLeave.star C x).card * Nat.choose k t = (SimpleLeave.star E x).card

/-- Proof: `Paper049.for_enough`. -/
def claim_enough : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A H : Finset α} {k t m : ℕ}
      {E P : Finset (Finset α)},
    t ≤ k → A ⊆ H → E ⊆ SimpleLeave.faces V A (t + 1) →
    E.card = m * Nat.choose (k + 1) (t + 1) →
    P ⊆ SimpleLeave.faces V A (k + 1) → SimpleLeave.faces H A (k + 1) ⊆ P →
    (∀ T ∈ E, ¬ T ⊆ H → ∃ B ∈ P, T ⊆ B) → m ≤ P.card

/-- Proof: `Paper049.for_candidates`. -/
def claim_candidates : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A H : Finset α} {k t m : ℕ}
      {E C : Finset (Finset α)} {L : α → Finset (Finset α)},
    A ⊆ H → t ≤ k → 0 < m → E ⊆ SimpleLeave.faces V A (t + 1) →
    E.card = m * Nat.choose (k + 1) (t + 1) →
    (∀ x ∈ V \ A, x ∈ H → m * Nat.choose k t ≤ (SimpleLeave.star E x).card) →
    (∀ x ∈ V \ H, SimpleLeave.Pencil V A k t E x (L x)) →
    C ⊆ SimpleLeave.candidates V A H (k + 1) L → C.card = m →
    SimpleLeave.Solves V A (k + 1) (t + 1) m E C

/-- Proof: `Paper049.for_inherit`. -/
def claim_inherit : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m d : ℕ}
      {E : Finset (Finset α)} {x : α},
    SimpleLeave.Checks V A (k + 1) (t + 1) m E → x ∉ A → d < m →
    SimpleLeave.Checks V (insert x A) k t d (SimpleLeave.star E x)

/-- Proof: `Paper049.for_anchored`. -/
def claim_anchored : Prop :=
  ∀ {α : Type} [DecidableEq α] (V : Finset α) (m : ℕ) (A : Finset α)
      (k t : ℕ) (E : Finset (Finset α)),
    A ⊆ V → t ≤ k → m < t → E ⊆ SimpleLeave.faces V A t →
    E.card = m * Nat.choose k t → SimpleLeave.Checks V A k t m E →
    ∃ C, SimpleLeave.Solves V A k t m E C

/-- Proof: `Paper049.for_gluing`. -/
def claim_gluing : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A H : Finset α} {k t m : ℕ}
      {E : Finset (Finset α)} {L : α → Finset (Finset α)},
    A ⊆ H → H ⊆ V → t ≤ k → 0 < m → E ⊆ SimpleLeave.faces V A (t + 1) →
    E.card = m * Nat.choose (k + 1) (t + 1) →
    (∀ x ∈ V \ A, x ∈ H → m * Nat.choose k t ≤ (SimpleLeave.star E x).card) →
    (∀ x ∈ V \ H, SimpleLeave.Pencil V A k t E x (L x)) →
    (∀ x ∈ V \ H, ∀ y ∈ V \ H, ∀ B ∈ L x, y ∈ B → B ∈ L y) →
    ∃ C, SimpleLeave.Solves V A (k + 1) (t + 1) m E C

/-- Proof: `Paper049.for_row_count`. -/
def claim_row_count : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
      {E C : Finset (Finset α)},
    C ⊆ SimpleLeave.faces V A k → C.card = m → E ⊆ SimpleLeave.faces V A t →
    E.card = m * Nat.choose k t → (∀ T ∈ E, ∃ B ∈ C, T ⊆ B) →
    SimpleLeave.Solves V A k t m E C

/-- Proof: `Paper049.for_restriction`. -/
def claim_restriction : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A I : Finset α} {k t m i : ℕ}
      {E C : Finset (Finset α)},
    SimpleLeave.Solves V A k t m E C → E ⊆ SimpleLeave.faces V A t →
    I ∈ SimpleLeave.faces V A i → i ≤ t → i ≤ k →
    SimpleLeave.Solves V I (k - i) (t - i) (SimpleLeave.load C I)
      (E.filter fun T => I ⊆ T) (C.filter fun B => I ⊆ B) ∧
    SimpleLeave.load E I = SimpleLeave.load C I * Nat.choose (k - i) (t - i)

/-- Proof: `Paper049.for_early`. -/
def claim_early : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t : ℕ} {E : Finset (Finset α)},
    A ⊆ V → 2 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t →
    E.card = t * Nat.choose k t → SimpleLeave.Checks V A k t (t - 1) E →
    (∀ x ∈ V \ A, (SimpleLeave.star E x).card ≠ (t - 1) * Nat.choose (k - 1) (t - 1)) →
    ∃! C, SimpleLeave.Solves V A k t t E C

/-- Proof: `Paper049.for_subtract`. -/
def claim_subtract : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A B : Finset α} {E : Finset (Finset α)}
      {k t : ℕ},
    t < k → B ∈ SimpleLeave.faces V A k → SimpleLeave.faces B A t ⊆ E →
    (∀ I ∈ SimpleLeave.faces V A (t - 1),
      Nat.choose (k - (t - 1)) (t - (t - 1)) ∣ SimpleLeave.load E I) →
    ∀ I ∈ SimpleLeave.faces V A (t - 1),
      Nat.choose (k - (t - 1)) (t - (t - 1)) ∣ SimpleLeave.load (E \ SimpleLeave.faces B A t) I

/-- Proof: `Paper049.for_one_lift`. -/
def claim_one_lift : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E X : Finset (Finset α)}
      {k t : ℕ} {x : α},
    A ⊆ V → 3 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t → E.card = t * Nat.choose k t →
    (∀ I ∈ SimpleLeave.faces V A 1, Nat.choose (k - 1) (t - 1) ∣ SimpleLeave.load E I) →
    (∀ I ∈ SimpleLeave.faces V A (t - 1),
      Nat.choose (k - (t - 1)) (t - (t - 1)) ∣ SimpleLeave.load E I) →
    x ∈ V \ A →
    SimpleLeave.Solves V (insert x A) (k - 1) (t - 1) (t - 1) (E.filter fun T => x ∈ T) X →
    ∃ B ∈ SimpleLeave.faces V A k, x ∉ B ∧ SimpleLeave.Solves V A k t t E (insert B X)

/-- Proof: `Paper049.for_one_point`. -/
def claim_one_point : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)}
      {k t : ℕ} {x : α},
    A ⊆ V → 3 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t → E.card = t * Nat.choose k t →
    SimpleLeave.Checks V A k t (t - 1) E → x ∈ V \ A →
    (E.filter fun T => x ∈ T).card = (t - 1) * Nat.choose (k - 1) (t - 1) →
    ((∃! C, SimpleLeave.Solves V A k t t E C) ↔
    ∃! X, SimpleLeave.Solves V (insert x A) (k - 1) (t - 1) (t - 1) (SimpleLeave.star E x) X)

/-- Proof: `Paper049.for_all_anchors`. -/
def claim_all_anchors : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t : ℕ} {E : Finset (Finset α)},
    A ⊆ V → 2 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t →
    E.card = t * Nat.choose k t → SimpleLeave.Checks V A k t (t - 1) E →
    ((∃! C, SimpleLeave.Solves V A k t t E C) ↔
    ∀ I ∈ SimpleLeave.faces V A (t - 2), SimpleLeave.load E I = 2 * Nat.choose (k - (t - 2)) 2 →
      ∃ F, SimpleLeave.Solves V I (k - (t - 2)) 2 2 (E.filter fun T => I ⊆ T) F)

/-- Proof: `Paper049.for_pair_labels`. -/
def claim_pair_labels : Prop :=
  ∀ {α : Type} [DecidableEq α] {V I : Finset α} {k t : ℕ}
      {E C : Finset (Finset α)},
    2 ≤ t → t < k → I ⊆ V → I.card = t - 2 →
    (SimpleLeave.Solves V I (k - (t - 2)) 2 2 (E.filter fun T => I ⊆ T) C ↔
    C.card = 2 ∧ (∀ B ∈ C, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
      ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
        (C.filter fun B => J ⊆ B).card = if I ∪ J ∈ E then 1 else 0)

/-- Proof: `Paper049.for_terminal_point`. -/
def claim_terminal_point : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)} {k : ℕ},
    A ⊆ V → 2 < k → E ⊆ SimpleLeave.faces V A 2 →
    E.card = 2 * Nat.choose k 2 → SimpleLeave.Checks V A k 2 1 E →
    ∃ x ∈ V \ A, (E.filter fun T => x ∈ T).card = k - 1

/-- Proof: `Paper049.for_terminal_size`. -/
def claim_terminal_size : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)} {x : α},
    E ⊆ SimpleLeave.faces V A 2 → x ∈ V \ A →
    (SimpleLeave.pairBlock V A E x).card = A.card + 1 + (SimpleLeave.star E x).card

/-- Proof: `Paper049.for_terminal_width`. -/
def claim_terminal_width : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)}
      {k : ℕ} {x : α},
    A ⊆ V → 2 < k → E ⊆ SimpleLeave.faces V A 2 → x ∈ V \ A → (SimpleLeave.star E x).card = k - 1 →
    SimpleLeave.pairBlock V A E x ∈ SimpleLeave.faces V A k

/-- Proof: `Paper049.for_terminal_forced`. -/
def claim_terminal_forced : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E C : Finset (Finset α)}
      {k : ℕ} {x : α},
    2 < k → E ⊆ SimpleLeave.faces V A 2 → x ∈ V \ A → (SimpleLeave.star E x).card = k - 1 →
    SimpleLeave.Solves V A k 2 2 E C → SimpleLeave.pairBlock V A E x ∈ C

/-- Proof: `Paper049.for_terminal`. -/
def claim_terminal : Prop :=
  ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)}
      {k : ℕ} {x : α},
    A ⊆ V → 2 < k → E ⊆ SimpleLeave.faces V A 2 →
    E.card = 2 * Nat.choose k 2 → SimpleLeave.Checks V A k 2 1 E →
    x ∈ V \ A → (E.filter fun T => x ∈ T).card = k - 1 →
    ((∃! C, SimpleLeave.Solves V A k 2 2 E C) ↔
    SimpleLeave.faces (insert x A ∪ V.filter (fun y => insert y (insert x A) ∈ E)) A 2 ⊆ E)

/-- Proof: `Paper049.for_path`. -/
def claim_path : Prop :=
  ∀ {α : Type} [DecidableEq α] (V : Finset α) (r : ℕ) (A : Finset α)
      (k : ℕ) (E : Finset (Finset α)),
    A ⊆ V → r + 2 < k → E ⊆ SimpleLeave.faces V A (r + 2) →
    E.card = (r + 2) * Nat.choose k (r + 2) → SimpleLeave.Checks V A k (r + 2) (r + 1) E →
    ∀ b : Bool, SimpleLeave.follows V r A k E b ↔
      (b = true ↔ ∃! C, SimpleLeave.Solves V A k (r + 2) (r + 2) E C)

/-- Proof: `Paper049.for_leave_count`. -/
def claim_leave_count : Prop :=
  ∀ {α : Type} [DecidableEq α] {V I : Finset α} {t k : ℕ}
      {P : Finset (Finset α)},
    P ⊆ V.powersetCard k → (∀ T ∈ V.powersetCard t, SimpleLeave.load P T ≤ 1) →
    t ≤ k → I ⊆ V → I.card ≤ t →
    SimpleLeave.load (SimpleLeave.uncovered V t P) I +
      SimpleLeave.load P I * Nat.choose (k - I.card) (t - I.card) =
      Nat.choose (V.card - I.card) (t - I.card)

/-- Proof: `Paper049.for_added_count`. -/
def claim_added_count : Prop :=
  ∀ {α : Type} [DecidableEq α] {V : Finset α} {t k m : ℕ}
      {P D : Finset (Finset α)},
    SimpleLeave.Retains V t k P D → t ≤ k →
    (P.card + m) * Nat.choose k t = Nat.choose V.card t → (D \ P).card = m

/-- Proof: `Paper049.for_link_count`. -/
def claim_link_count : Prop :=
  ∀ {α : Type} [DecidableEq α] {V I : Finset α} {t k : ℕ}
      {P D : Finset (Finset α)},
    SimpleLeave.Retains V t k P D → t ≤ k → I ⊆ V → I.card ≤ t →
    SimpleLeave.load D I * Nat.choose (k - I.card) (t - I.card) =
      Nat.choose (V.card - I.card) (t - I.card)

/-- Proof: `Paper049.for_trigger`. -/
def claim_trigger : Prop :=
  ∀ {α : Type} [DecidableEq α] {V I : Finset α} {k t : ℕ}
      {P : Finset (Finset α)},
    2 ≤ t → t ≤ k → P ⊆ V.powersetCard k → (∀ T ∈ V.powersetCard t, SimpleLeave.load P T ≤ 1) →
    I ⊆ V → I.card = t - 2 →
    (SimpleLeave.load (SimpleLeave.uncovered V t P) I = 2 * Nat.choose (k - (t - 2)) 2 ↔
      (SimpleLeave.load P I + 2) * Nat.choose (k - I.card) 2 = Nat.choose (V.card - I.card) 2)

/-- Proof: `Paper049.for_pair_edge`. -/
def claim_pair_edge : Prop :=
  ∀ {α : Type} [DecidableEq α] {V I J : Finset α} {t : ℕ} (P : Finset (Finset α)),
    2 ≤ t → I ⊆ V → I.card = t - 2 → J ⊆ V \ I → J.card = 2 →
    (if I ∪ J ∈ SimpleLeave.uncovered V t P then 1 else 0 : ℕ) =
      (if SimpleLeave.load P (I ∪ J) = 0 then 1 else 0)

/-- Proof: `Paper049.for_determined`. -/
def claim_determined : Prop :=
  ∀ {α : Type} [DecidableEq α] {V : Finset α} {k t : ℕ}
      {P C D : Finset (Finset α)},
    t ≤ k → (P.card + t) * Nat.choose k t = Nat.choose V.card t →
    SimpleLeave.Retains V t k P C → SimpleLeave.Retains V t k P D → C = D

/-- Proof: `Paper049.for_decision`. -/
def claim_decision : Prop :=
  ∀ {α : Type} [DecidableEq α] {V : Finset α} {k t : ℕ} {P : Finset (Finset α)},
    2 ≤ t → t < k → P ⊆ V.powersetCard k → (∀ T ∈ V.powersetCard t, SimpleLeave.load P T ≤ 1) →
    (P.card + t) * Nat.choose k t = Nat.choose V.card t →
    (∀ i : ℕ, 1 ≤ i → i < t → Nat.choose (k - i) (t - i) ∣ Nat.choose (V.card - i) (t - i)) →
    ((∃ D, SimpleLeave.Retains V t k P D) ↔ SimpleLeave.PairRepairs V t k P)

/-- Proof: `SimpleLeave.EightLabels.admissible`. -/
def claim_eight_admissible : Prop :=
  ∀ i : ℕ, i < 3 →
    Nat.choose (4 - i) (3 - i) ∣ Nat.choose (SimpleLeave.EightLabels.points.card - i) (3 - i)

/-- Proof: `SimpleLeave.EightLabels.two_missing`. -/
def claim_eight_short : Prop :=
  SimpleLeave.EightLabels.Input SimpleLeave.EightLabels.near 2 ∧
  SimpleLeave.Retains SimpleLeave.EightLabels.points 3 4
      SimpleLeave.EightLabels.near SimpleLeave.EightLabels.full ∧
  ∀ D, SimpleLeave.Retains SimpleLeave.EightLabels.points 3 4
      SimpleLeave.EightLabels.near D →
      D = SimpleLeave.EightLabels.full

/-- Proof: `SimpleLeave.EightLabels.three_pass`. -/
def claim_eight_pass : Prop :=
  SimpleLeave.EightLabels.Input SimpleLeave.EightLabels.good 3 ∧
  SimpleLeave.PairRepairs SimpleLeave.EightLabels.points 3 4
      SimpleLeave.EightLabels.good ∧
  SimpleLeave.Retains SimpleLeave.EightLabels.points 3 4
      SimpleLeave.EightLabels.good SimpleLeave.EightLabels.full ∧
  SimpleLeave.EightLabels.full \ SimpleLeave.EightLabels.good = SimpleLeave.EightLabels.extras ∧
  ∀ D, SimpleLeave.Retains SimpleLeave.EightLabels.points 3 4
      SimpleLeave.EightLabels.good D →
      D = SimpleLeave.EightLabels.full

/-- Proof: `SimpleLeave.EightLabels.three_fail`. -/
def claim_eight_fail : Prop :=
  SimpleLeave.EightLabels.Input SimpleLeave.EightLabels.bad 3 ∧
  ¬ SimpleLeave.PairRepairs SimpleLeave.EightLabels.points 3 4
      SimpleLeave.EightLabels.bad ∧
  ¬ ∃ D, SimpleLeave.Retains SimpleLeave.EightLabels.points 3 4
      SimpleLeave.EightLabels.bad D

/-- Proof: `SimpleLeave.EightLabels.two_graphs`. -/
def claim_eight_graphs : Prop :=
  SimpleLeave.star (SimpleLeave.uncovered SimpleLeave.EightLabels.points 3
      SimpleLeave.EightLabels.good) 0 =
    SimpleLeave.PairEndCases.triangles ∧
  SimpleLeave.star (SimpleLeave.uncovered SimpleLeave.EightLabels.points 3
      SimpleLeave.EightLabels.bad) 0 =
    SimpleLeave.PairEndCases.sixCycle

/-- Proof: `SimpleLeave.EightLabels.two_answers`. -/
def claim_eight_answers : Prop :=
  ∀ b : Bool,
    (SimpleLeave.follows SimpleLeave.EightLabels.points 1 ∅ 4
      (SimpleLeave.uncovered SimpleLeave.EightLabels.points 3
        SimpleLeave.EightLabels.good) b ↔ b = true) ∧
    (SimpleLeave.follows SimpleLeave.EightLabels.points 1 ∅ 4
      (SimpleLeave.uncovered SimpleLeave.EightLabels.points 3
        SimpleLeave.EightLabels.bad) b ↔ b = false)

/-- Proof: `SimpleLeave.PairEndCases.meeting`. -/
def claim_meeting : Prop :=
  (SimpleLeave.star SimpleLeave.PairEndCases.triangles 1).card = 4 ∧
  SimpleLeave.pairBlock SimpleLeave.PairEndCases.points SimpleLeave.PairEndCases.root
      SimpleLeave.PairEndCases.triangles 2 = {0,1,2,3} ∧
  SimpleLeave.pairBlock SimpleLeave.PairEndCases.points SimpleLeave.PairEndCases.root
      SimpleLeave.PairEndCases.triangles 4 = {0,1,4,5} ∧
  ∃! C, SimpleLeave.Solves SimpleLeave.PairEndCases.points SimpleLeave.PairEndCases.root 3 2 2
      SimpleLeave.PairEndCases.triangles C

/-- Proof: `SimpleLeave.PairEndCases.cycle_failure`. -/
def claim_cycle : Prop :=
  SimpleLeave.pairBlock SimpleLeave.PairEndCases.points SimpleLeave.PairEndCases.root
      SimpleLeave.PairEndCases.sixCycle 1 = {0,1,3,5} ∧
  ¬ ∃ C, SimpleLeave.Solves SimpleLeave.PairEndCases.points SimpleLeave.PairEndCases.root 3 2 2
      SimpleLeave.PairEndCases.sixCycle C

/-- Proof: `SimpleLeave.PairEndCases.isolate`. -/
def claim_isolate : Prop :=
  (SimpleLeave.star SimpleLeave.PairEndCases.sixCycle 7).card = 0 ∧
  SimpleLeave.pairBlock SimpleLeave.PairEndCases.points SimpleLeave.PairEndCases.root
      SimpleLeave.PairEndCases.sixCycle 7 = {0,7} ∧
  SimpleLeave.faces (SimpleLeave.pairBlock SimpleLeave.PairEndCases.points
      SimpleLeave.PairEndCases.root SimpleLeave.PairEndCases.sixCycle 7)
    SimpleLeave.PairEndCases.root 2 ⊆ SimpleLeave.PairEndCases.sixCycle

/-- Proof: `SimpleLeave.ThresholdFloor.floor_trap`. -/
def claim_floor_at_threshold : Prop :=
  SimpleLeave.ThresholdFloor.old ⊆ SimpleLeave.ThresholdFloor.points.powersetCard 4 ∧
  (∀ T ∈ SimpleLeave.ThresholdFloor.points.powersetCard 2,
      SimpleLeave.load SimpleLeave.ThresholdFloor.old T ≤ 1) ∧
  SimpleLeave.ThresholdFloor.old.card + 2 =
    Nat.choose SimpleLeave.ThresholdFloor.points.card 2 / Nat.choose 4 2 ∧
  (∀ i : ℕ, 1 ≤ i → i < 2 →
    Nat.choose (4 - i) (2 - i) ∣ Nat.choose (SimpleLeave.ThresholdFloor.points.card - i) (2 - i)) ∧
  SimpleLeave.PairRepairs SimpleLeave.ThresholdFloor.points 2 4
      SimpleLeave.ThresholdFloor.old ∧
  ¬ ∃ D, SimpleLeave.Retains SimpleLeave.ThresholdFloor.points 2 4
      SimpleLeave.ThresholdFloor.old D

/-- Proof: `SimpleLeave.SevenLabels.admissible`. -/
def claim_seven_admissible : Prop :=
  ∀ i : ℕ, i < 2 →
    Nat.choose (3 - i) (2 - i) ∣ Nat.choose (SimpleLeave.SevenLabels.points.card - i) (2 - i)

/-- Proof: `SimpleLeave.SevenLabels.one_short`. -/
def claim_seven_short : Prop :=
  SimpleLeave.Retains SimpleLeave.SevenLabels.points 2 3
      SimpleLeave.SevenLabels.six SimpleLeave.SevenLabels.seven ∧
  SimpleLeave.SevenLabels.seven \ SimpleLeave.SevenLabels.six = {{0,4,5}} ∧
  ∀ D, SimpleLeave.Retains SimpleLeave.SevenLabels.points 2 3
      SimpleLeave.SevenLabels.six D →
      D = SimpleLeave.SevenLabels.seven

/-- Proof: `SimpleLeave.SevenLabels.two_short`. -/
def claim_seven_blocked : Prop :=
  SimpleLeave.SevenLabels.five ⊆ SimpleLeave.SevenLabels.points.powersetCard 3 ∧
  (∀ T ∈ SimpleLeave.SevenLabels.points.powersetCard 2,
      SimpleLeave.load SimpleLeave.SevenLabels.five T ≤ 1) ∧
  SimpleLeave.SevenLabels.five.card + 2 =
    Nat.choose SimpleLeave.SevenLabels.points.card 2 / Nat.choose 3 2 ∧
  ¬ ∃ D, SimpleLeave.Retains SimpleLeave.SevenLabels.points 2 3
      SimpleLeave.SevenLabels.five D

/-- Proof: `SimpleLeave.SevenLabels.floor_failure`. -/
def claim_floor_below : Prop :=
  SimpleLeave.SevenLabels.quads ⊆ SimpleLeave.SevenLabels.points.powersetCard 4 ∧
  (∀ T ∈ SimpleLeave.SevenLabels.points.powersetCard 2,
      SimpleLeave.load SimpleLeave.SevenLabels.quads T ≤ 1) ∧
  SimpleLeave.SevenLabels.quads.card + 1 =
    Nat.choose SimpleLeave.SevenLabels.points.card 2 / Nat.choose 4 2 ∧
  Nat.choose (4 - 1) (2 - 1) ∣ Nat.choose (SimpleLeave.SevenLabels.points.card - 1) (2 - 1) ∧
  ¬ ∃ D, SimpleLeave.Retains SimpleLeave.SevenLabels.points 2 4
      SimpleLeave.SevenLabels.quads D

/-- Proof: `SimpleLeave.FourLabels.point_failure`. -/
def claim_point_failure : Prop :=
  SimpleLeave.FourLabels.old ⊆ SimpleLeave.FourLabels.points.powersetCard 3 ∧
  (∀ T ∈ SimpleLeave.FourLabels.points.powersetCard 2,
      SimpleLeave.load SimpleLeave.FourLabels.old T ≤ 1) ∧
  (SimpleLeave.FourLabels.old.card + 1) * Nat.choose 3 2 =
    Nat.choose SimpleLeave.FourLabels.points.card 2 ∧
  ¬ ∃ D, SimpleLeave.Retains SimpleLeave.FourLabels.points 2 3
      SimpleLeave.FourLabels.old D

/-- Proof: `SimpleLeave.ThirteenLabels.admissible`. -/
def claim_plane_admissible : Prop :=
  ∀ i : ℕ, i < 2 →
    Nat.choose (4 - i) (2 - i) ∣ Nat.choose (SimpleLeave.ThirteenLabels.points.card - i) (2 - i)

/-- Proof: `SimpleLeave.ThirteenLabels.recover_four_set`. -/
def claim_plane : Prop :=
  SimpleLeave.ThirteenLabels.dozen.card = 12 ∧
  SimpleLeave.Retains SimpleLeave.ThirteenLabels.points 2 4
      SimpleLeave.ThirteenLabels.dozen SimpleLeave.ThirteenLabels.plane ∧
  SimpleLeave.ThirteenLabels.plane \ SimpleLeave.ThirteenLabels.dozen = {{0,1,3,9}} ∧
  ∀ D, SimpleLeave.Retains SimpleLeave.ThirteenLabels.points 2 4
      SimpleLeave.ThirteenLabels.dozen D →
      D = SimpleLeave.ThirteenLabels.plane

end RefereeStatement

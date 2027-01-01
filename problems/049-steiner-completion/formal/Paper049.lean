import PairAnswers
import SteinerPlane

/-!
The common statement reader compares closed propositions. As in Paper 047,
specialize the general results to one universe here. The separate type audit
also checks each original declaration at an arbitrary level. All proofs below
are direct applications of the original theorems.
-/

namespace Paper049

set_option autoImplicit false

theorem for_short_leave :
    ∀ {α : Type} [DecidableEq α] (V : Finset α) (t k m : ℕ) (E : Finset (Finset α)),
      t < k → m < t →
      (∀ T ∈ E, T ⊆ V ∧ T.card = t) →
      E.card = m * Nat.choose k t →
      (∀ I : Finset α, I ⊆ V → 1 ≤ I.card → I.card ≤ m →
        Nat.choose (k - I.card) (t - I.card) ∣ (E.filter fun T => I ⊆ T).card) →
      ∃! F : Finset (Finset α), F.card = m ∧ (∀ B ∈ F, B ⊆ V ∧ B.card = k) ∧
        ∀ T : Finset α, T ⊆ V → T.card = t →
          (F.filter fun B => T ⊆ B).card = if T ∈ E then 1 else 0 :=
  @SimpleLeave.all_widths.{0}

theorem for_short_ranks :
    ∀ {α : Type} [DecidableEq α] {V : Finset α} {t k m : ℕ} {P : Finset (Finset α)},
      t < k → m < t → P ⊆ V.powersetCard k →
      (∀ T ∈ V.powersetCard t, (P.filter fun B => T ⊆ B).card ≤ 1) →
      (P.card + m) * Nat.choose k t = Nat.choose V.card t →
      (∀ i : ℕ, 1 ≤ i → i ≤ m →
        Nat.choose (k - i) (t - i) ∣ Nat.choose (V.card - i) (t - i)) →
      ∃! D : Finset (Finset α), P ⊆ D ∧ D ⊆ V.powersetCard k ∧
        ∀ T ∈ V.powersetCard t, (D.filter fun B => T ⊆ B).card = 1 :=
  @SimpleLeave.extend_through.{0}

theorem for_short_packing :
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
        (D \ P).card = m :=
  @SimpleLeave.steiner_extension.{0}

theorem for_leave_pairs :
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
            (F.filter fun B => J ⊆ B).card = if I ∪ J ∈ E then 1 else 0) :=
  @SimpleLeave.boundary_iff.{0}

theorem for_packing_pairs :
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
      ∀ D, SimpleLeave.Retains V t k P D → (D \ P).card = t :=
  @SimpleLeave.steiner_threshold.{0}

theorem for_packing_path :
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
          ∀ T ∈ V.powersetCard (r + 2), (D.filter fun B => T ⊆ B).card = 1) :=
  @SimpleLeave.Threshold.steiner_path.{0}

theorem for_recovery :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
        {E C : Finset (Finset α)},
      SimpleLeave.Solves V A k t m E C → t ≤ k → m ≤ t →
      C = (SimpleLeave.faces V A k).filter fun B => SimpleLeave.faces B A t ⊆ E :=
  @SimpleLeave.Solves.recover.{0}

theorem for_uniqueness :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
        {E C : Finset (Finset α)},
      t ≤ k → m ≤ t → ∀ {D : Finset (Finset α)},
        SimpleLeave.Solves V A k t m E C → SimpleLeave.Solves V A k t m E D → C = D :=
  @SimpleLeave.unique.{0}

theorem for_forced :
    ∀ {α : Type} [DecidableEq α] {V A B : Finset α} {k t m : ℕ}
        {E C : Finset (Finset α)},
      SimpleLeave.Solves V A k t m E C → t ≤ k → m ≤ t → B ∈ SimpleLeave.faces V A k →
      SimpleLeave.faces B A t ⊆ E → B ∈ C :=
  @SimpleLeave.Solves.forced.{0}

theorem for_agreement :
    ∀ {α : Type} [DecidableEq α] {V A B : Finset α} {x y : α} {k t : ℕ}
        {E X Y : Finset (Finset α)},
      t ≤ k → SimpleLeave.Pencil V A k t E x X → SimpleLeave.Pencil V A k t E y Y →
      B ∈ X → y ∈ B → B ∈ Y :=
  @SimpleLeave.Pencil.agree.{0}

theorem for_saturation :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
        {E C : Finset (Finset α)},
      C ⊆ SimpleLeave.faces V A (k + 1) → C.card = m → E ⊆ SimpleLeave.faces V A (t + 1) →
      E.card = m * Nat.choose (k + 1) (t + 1) →
      (∀ x ∈ V \ A, (SimpleLeave.star C x).card * Nat.choose k t ≤ (SimpleLeave.star E x).card) →
      ∀ x ∈ V \ A, (SimpleLeave.star C x).card * Nat.choose k t = (SimpleLeave.star E x).card :=
  @SimpleLeave.saturated.{0}

theorem for_enough :
    ∀ {α : Type} [DecidableEq α] {V A H : Finset α} {k t m : ℕ}
        {E P : Finset (Finset α)},
      t ≤ k → A ⊆ H → E ⊆ SimpleLeave.faces V A (t + 1) →
      E.card = m * Nat.choose (k + 1) (t + 1) →
      P ⊆ SimpleLeave.faces V A (k + 1) → SimpleLeave.faces H A (k + 1) ⊆ P →
      (∀ T ∈ E, ¬ T ⊆ H → ∃ B ∈ P, T ⊆ B) → m ≤ P.card :=
  @SimpleLeave.enough_candidates.{0}

theorem for_candidates :
    ∀ {α : Type} [DecidableEq α] {V A H : Finset α} {k t m : ℕ}
        {E C : Finset (Finset α)} {L : α → Finset (Finset α)},
      A ⊆ H → t ≤ k → 0 < m → E ⊆ SimpleLeave.faces V A (t + 1) →
      E.card = m * Nat.choose (k + 1) (t + 1) →
      (∀ x ∈ V \ A, x ∈ H → m * Nat.choose k t ≤ (SimpleLeave.star E x).card) →
      (∀ x ∈ V \ H, SimpleLeave.Pencil V A k t E x (L x)) →
      C ⊆ SimpleLeave.candidates V A H (k + 1) L → C.card = m →
      SimpleLeave.Solves V A (k + 1) (t + 1) m E C :=
  @SimpleLeave.solve_candidates.{0}

theorem for_inherit :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m d : ℕ}
        {E : Finset (Finset α)} {x : α},
      SimpleLeave.Checks V A (k + 1) (t + 1) m E → x ∉ A → d < m →
      SimpleLeave.Checks V (insert x A) k t d (SimpleLeave.star E x) :=
  @SimpleLeave.Checks.child.{0}

theorem for_anchored :
    ∀ {α : Type} [DecidableEq α] (V : Finset α) (m : ℕ) (A : Finset α)
        (k t : ℕ) (E : Finset (Finset α)),
      A ⊆ V → t ≤ k → m < t → E ⊆ SimpleLeave.faces V A t →
      E.card = m * Nat.choose k t → SimpleLeave.Checks V A k t m E →
      ∃ C, SimpleLeave.Solves V A k t m E C :=
  @SimpleLeave.anchored.{0}

theorem for_gluing :
    ∀ {α : Type} [DecidableEq α] {V A H : Finset α} {k t m : ℕ}
        {E : Finset (Finset α)} {L : α → Finset (Finset α)},
      A ⊆ H → H ⊆ V → t ≤ k → 0 < m → E ⊆ SimpleLeave.faces V A (t + 1) →
      E.card = m * Nat.choose (k + 1) (t + 1) →
      (∀ x ∈ V \ A, x ∈ H → m * Nat.choose k t ≤ (SimpleLeave.star E x).card) →
      (∀ x ∈ V \ H, SimpleLeave.Pencil V A k t E x (L x)) →
      (∀ x ∈ V \ H, ∀ y ∈ V \ H, ∀ B ∈ L x, y ∈ B → B ∈ L y) →
      ∃ C, SimpleLeave.Solves V A (k + 1) (t + 1) m E C :=
  @SimpleLeave.assemble_lists.{0}

theorem for_row_count :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t m : ℕ}
        {E C : Finset (Finset α)},
      C ⊆ SimpleLeave.faces V A k → C.card = m → E ⊆ SimpleLeave.faces V A t →
      E.card = m * Nat.choose k t → (∀ T ∈ E, ∃ B ∈ C, T ⊆ B) →
      SimpleLeave.Solves V A k t m E C :=
  @SimpleLeave.exact_rows.{0}

theorem for_restriction :
    ∀ {α : Type} [DecidableEq α] {V A I : Finset α} {k t m i : ℕ}
        {E C : Finset (Finset α)},
      SimpleLeave.Solves V A k t m E C → E ⊆ SimpleLeave.faces V A t →
      I ∈ SimpleLeave.faces V A i → i ≤ t → i ≤ k →
      SimpleLeave.Solves V I (k - i) (t - i) (SimpleLeave.load C I)
        (E.filter fun T => I ⊆ T) (C.filter fun B => I ⊆ B) ∧
      SimpleLeave.load E I = SimpleLeave.load C I * Nat.choose (k - i) (t - i) :=
  @SimpleLeave.PairGlobal.restrict_split.{0}

theorem for_early :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t : ℕ} {E : Finset (Finset α)},
      A ⊆ V → 2 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t →
      E.card = t * Nat.choose k t → SimpleLeave.Checks V A k t (t - 1) E →
      (∀ x ∈ V \ A, (SimpleLeave.star E x).card ≠ (t - 1) * Nat.choose (k - 1) (t - 1)) →
      ∃! C, SimpleLeave.Solves V A k t t E C :=
  @SimpleLeave.no_critical.{0}

theorem for_subtract :
    ∀ {α : Type} [DecidableEq α] {V A B : Finset α} {E : Finset (Finset α)}
        {k t : ℕ},
      t < k → B ∈ SimpleLeave.faces V A k → SimpleLeave.faces B A t ⊆ E →
      (∀ I ∈ SimpleLeave.faces V A (t - 1),
        Nat.choose (k - (t - 1)) (t - (t - 1)) ∣ SimpleLeave.load E I) →
      ∀ I ∈ SimpleLeave.faces V A (t - 1),
        Nat.choose (k - (t - 1)) (t - (t - 1)) ∣ SimpleLeave.load (E \ SimpleLeave.faces B A t) I :=
  @SimpleLeave.subtract_shadow.{0}

theorem for_one_lift :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E X : Finset (Finset α)}
        {k t : ℕ} {x : α},
      A ⊆ V → 3 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t → E.card = t * Nat.choose k t →
      (∀ I ∈ SimpleLeave.faces V A 1, Nat.choose (k - 1) (t - 1) ∣ SimpleLeave.load E I) →
      (∀ I ∈ SimpleLeave.faces V A (t - 1),
        Nat.choose (k - (t - 1)) (t - (t - 1)) ∣ SimpleLeave.load E I) →
      x ∈ V \ A →
      SimpleLeave.Solves V (insert x A) (k - 1) (t - 1) (t - 1) (E.filter fun T => x ∈ T) X →
      ∃ B ∈ SimpleLeave.faces V A k, x ∉ B ∧ SimpleLeave.Solves V A k t t E (insert B X) :=
  @SimpleLeave.single_lift.{0}

theorem for_one_point :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)}
        {k t : ℕ} {x : α},
      A ⊆ V → 3 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t → E.card = t * Nat.choose k t →
      SimpleLeave.Checks V A k t (t - 1) E → x ∈ V \ A →
      (E.filter fun T => x ∈ T).card = (t - 1) * Nat.choose (k - 1) (t - 1) →
      ((∃! C, SimpleLeave.Solves V A k t t E C) ↔
      ∃! X, SimpleLeave.Solves V (insert x A) (k - 1) (t - 1) (t - 1) (SimpleLeave.star E x) X) :=
  @SimpleLeave.single_descent.{0}

theorem for_all_anchors :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {k t : ℕ} {E : Finset (Finset α)},
      A ⊆ V → 2 ≤ t → t < k → E ⊆ SimpleLeave.faces V A t →
      E.card = t * Nat.choose k t → SimpleLeave.Checks V A k t (t - 1) E →
      ((∃! C, SimpleLeave.Solves V A k t t E C) ↔
      ∀ I ∈ SimpleLeave.faces V A (t - 2), SimpleLeave.load E I = 2 * Nat.choose (k - (t - 2)) 2 →
        ∃ F, SimpleLeave.Solves V I (k - (t - 2)) 2 2 (E.filter fun T => I ⊆ T) F) :=
  @SimpleLeave.boundary_anchored_iff.{0}

theorem for_pair_labels :
    ∀ {α : Type} [DecidableEq α] {V I : Finset α} {k t : ℕ}
        {E C : Finset (Finset α)},
      2 ≤ t → t < k → I ⊆ V → I.card = t - 2 →
      (SimpleLeave.Solves V I (k - (t - 2)) 2 2 (E.filter fun T => I ⊆ T) C ↔
      C.card = 2 ∧ (∀ B ∈ C, B ⊆ V ∧ I ⊆ B ∧ B.card = k) ∧
        ∀ J : Finset α, J ⊆ V \ I → J.card = 2 →
          (C.filter fun B => J ⊆ B).card = if I ∪ J ∈ E then 1 else 0) :=
  @SimpleLeave.PairGlobal.link_iff.{0}

theorem for_terminal_point :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)} {k : ℕ},
      A ⊆ V → 2 < k → E ⊆ SimpleLeave.faces V A 2 →
      E.card = 2 * Nat.choose k 2 → SimpleLeave.Checks V A k 2 1 E →
      ∃ x ∈ V \ A, (E.filter fun T => x ∈ T).card = k - 1 :=
  @SimpleLeave.pair_point.{0}

theorem for_terminal_size :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)} {x : α},
      E ⊆ SimpleLeave.faces V A 2 → x ∈ V \ A →
      (SimpleLeave.pairBlock V A E x).card = A.card + 1 + (SimpleLeave.star E x).card :=
  @SimpleLeave.pairBlock_card.{0}

theorem for_terminal_width :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)}
        {k : ℕ} {x : α},
      A ⊆ V → 2 < k → E ⊆ SimpleLeave.faces V A 2 → x ∈ V \ A → (SimpleLeave.star E x).card = k - 1 →
      SimpleLeave.pairBlock V A E x ∈ SimpleLeave.faces V A k :=
  @SimpleLeave.pairBlock_face.{0}

theorem for_terminal_forced :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E C : Finset (Finset α)}
        {k : ℕ} {x : α},
      2 < k → E ⊆ SimpleLeave.faces V A 2 → x ∈ V \ A → (SimpleLeave.star E x).card = k - 1 →
      SimpleLeave.Solves V A k 2 2 E C → SimpleLeave.pairBlock V A E x ∈ C :=
  @SimpleLeave.pairBlock_forced.{0}

theorem for_terminal :
    ∀ {α : Type} [DecidableEq α] {V A : Finset α} {E : Finset (Finset α)}
        {k : ℕ} {x : α},
      A ⊆ V → 2 < k → E ⊆ SimpleLeave.faces V A 2 →
      E.card = 2 * Nat.choose k 2 → SimpleLeave.Checks V A k 2 1 E →
      x ∈ V \ A → (E.filter fun T => x ∈ T).card = k - 1 →
      ((∃! C, SimpleLeave.Solves V A k 2 2 E C) ↔
      SimpleLeave.faces (insert x A ∪ V.filter (fun y => insert y (insert x A) ∈ E)) A 2 ⊆ E) :=
  @SimpleLeave.pair_end.{0}

theorem for_path :
    ∀ {α : Type} [DecidableEq α] (V : Finset α) (r : ℕ) (A : Finset α)
        (k : ℕ) (E : Finset (Finset α)),
      A ⊆ V → r + 2 < k → E ⊆ SimpleLeave.faces V A (r + 2) →
      E.card = (r + 2) * Nat.choose k (r + 2) → SimpleLeave.Checks V A k (r + 2) (r + 1) E →
      ∀ b : Bool, SimpleLeave.follows V r A k E b ↔
        (b = true ↔ ∃! C, SimpleLeave.Solves V A k (r + 2) (r + 2) E C) :=
  @SimpleLeave.path_iff.{0}

theorem for_leave_count :
    ∀ {α : Type} [DecidableEq α] {V I : Finset α} {t k : ℕ}
        {P : Finset (Finset α)},
      P ⊆ V.powersetCard k → (∀ T ∈ V.powersetCard t, SimpleLeave.load P T ≤ 1) →
      t ≤ k → I ⊆ V → I.card ≤ t →
      SimpleLeave.load (SimpleLeave.uncovered V t P) I +
        SimpleLeave.load P I * Nat.choose (k - I.card) (t - I.card) =
        Nat.choose (V.card - I.card) (t - I.card) :=
  @SimpleLeave.residual_identity.{0}

theorem for_added_count :
    ∀ {α : Type} [DecidableEq α] {V : Finset α} {t k m : ℕ}
        {P D : Finset (Finset α)},
      SimpleLeave.Retains V t k P D → t ≤ k →
      (P.card + m) * Nat.choose k t = Nat.choose V.card t → (D \ P).card = m :=
  @SimpleLeave.Retains.fresh_size.{0}

theorem for_link_count :
    ∀ {α : Type} [DecidableEq α] {V I : Finset α} {t k : ℕ}
        {P D : Finset (Finset α)},
      SimpleLeave.Retains V t k P D → t ≤ k → I ⊆ V → I.card ≤ t →
      SimpleLeave.load D I * Nat.choose (k - I.card) (t - I.card) =
        Nat.choose (V.card - I.card) (t - I.card) :=
  @SimpleLeave.Retains.link_count.{0}

theorem for_trigger :
    ∀ {α : Type} [DecidableEq α] {V I : Finset α} {k t : ℕ}
        {P : Finset (Finset α)},
      2 ≤ t → t ≤ k → P ⊆ V.powersetCard k → (∀ T ∈ V.powersetCard t, SimpleLeave.load P T ≤ 1) →
      I ⊆ V → I.card = t - 2 →
      (SimpleLeave.load (SimpleLeave.uncovered V t P) I = 2 * Nat.choose (k - (t - 2)) 2 ↔
        (SimpleLeave.load P I + 2) * Nat.choose (k - I.card) 2 = Nat.choose (V.card - I.card) 2) :=
  @SimpleLeave.Threshold.trigger.{0}

theorem for_pair_edge :
    ∀ {α : Type} [DecidableEq α] {V I J : Finset α} {t : ℕ} (P : Finset (Finset α)),
      2 ≤ t → I ⊆ V → I.card = t - 2 → J ⊆ V \ I → J.card = 2 →
      (if I ∪ J ∈ SimpleLeave.uncovered V t P then 1 else 0 : ℕ) =
        (if SimpleLeave.load P (I ∪ J) = 0 then 1 else 0) :=
  @SimpleLeave.Threshold.edge.{0}

theorem for_determined :
    ∀ {α : Type} [DecidableEq α] {V : Finset α} {k t : ℕ}
        {P C D : Finset (Finset α)},
      t ≤ k → (P.card + t) * Nat.choose k t = Nat.choose V.card t →
      SimpleLeave.Retains V t k P C → SimpleLeave.Retains V t k P D → C = D :=
  @SimpleLeave.Threshold.determined.{0}

theorem for_decision :
    ∀ {α : Type} [DecidableEq α] {V : Finset α} {k t : ℕ} {P : Finset (Finset α)},
      2 ≤ t → t < k → P ⊆ V.powersetCard k → (∀ T ∈ V.powersetCard t, SimpleLeave.load P T ≤ 1) →
      (P.card + t) * Nat.choose k t = Nat.choose V.card t →
      (∀ i : ℕ, 1 ≤ i → i < t → Nat.choose (k - i) (t - i) ∣ Nat.choose (V.card - i) (t - i)) →
      ((∃ D, SimpleLeave.Retains V t k P D) ↔ SimpleLeave.PairRepairs V t k P) :=
  @SimpleLeave.Threshold.decision.{0}

end Paper049

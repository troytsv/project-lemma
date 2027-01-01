import ReflectedBoundary

/- The portable statements use universe zero. The full checks bind the same
   propositions to their original theorems at independent universe levels. -/
namespace Paper053
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem total_six :
    ∀ {α : Type} (V : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj],
      (∀ i ∈ V, 6 ≤ (V.filter (G.Adj i)).card) →
      ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧ 11466 * S.card ≤ 3821 * V.card :=
  @Reflected.total_six.{0}

theorem six :
    ∀ {α : Type} {ι : Type} [DecidableEq α] [DecidableEq ι]
      (V : Finset α) (E : Finset ι) (F : ι → Finset α),
      (∀ i ∈ E, 6 ≤ (V.filter fun x => x ∈ F i).card) →
      ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F i) ∧
        11466 * S.card ≤ 2292 * V.card + 1529 * E.card :=
  @Reflected.six.{0, 0}

theorem transversal :
    ∀ {α : Type} {ι : Type} [DecidableEq α] [DecidableEq ι]
      (V : Finset α) (E : Finset ι) (F : ι → Finset α) {d : ℕ},
      4 ≤ d → (∀ i ∈ E, d + 1 ≤ (V.filter fun x => x ∈ F i).card) →
      ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F i) ∧
        ((d : ℝ) + 1) * S.card ≤ Reflected.vertex d * V.card + Reflected.edge d * E.card :=
  @Reflected.transversal.{0, 0}

theorem total_bound :
    ∀ {α : Type} (V : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj] {d : ℕ},
      4 ≤ d → (∀ i ∈ V, d + 1 ≤ (V.filter (G.Adj i)).card) →
      ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧
        ((d : ℝ) + 1) * S.card ≤ (Reflected.vertex d + Reflected.edge d) * V.card :=
  @Reflected.total_bound.{0}

theorem total_five :
    ∀ {α : Type} (V : Finset α) (G : SimpleGraph α) [DecidableRel G.Adj],
      (∀ i ∈ V, 5 ≤ (V.filter (G.Adj i)).card) →
      ∃ S ⊆ V, (∀ i ∈ V, ∃ x ∈ S, G.Adj i x) ∧ 51 * S.card ≤ 19 * V.card :=
  @Reflected.total_five.{0}

theorem five :
    ∀ {α : Type} {ι : Type} [DecidableEq α] [DecidableEq ι]
      (V : Finset α) (E : Finset ι) (F : ι → Finset α),
      (∀ i ∈ E, 5 ≤ (V.filter fun x => x ∈ F i).card) →
      ∃ S ⊆ V, (∀ i ∈ E, ∃ x ∈ S, x ∈ F i) ∧
        51 * S.card ≤ 11 * V.card + 8 * E.card :=
  @Reflected.five.{0, 0}

theorem cover_bound :
    ∀ {α : Type} {ι : Type} (V : Finset α) (I : Finset ι) (B : ι → Finset α) {d k t : ℕ},
      4 ≤ d → t + 1 ≤ V.card → k + (d + 1) ≤ V.card → (∀ i ∈ I, (B i).card ≤ k) →
      (∀ T ⊆ V, T.card = t → ∃ i ∈ I, T ⊆ B i) →
      ((d : ℝ) + 1) * ((t : ℝ) + 1) ≤ Reflected.vertex d * V.card + Reflected.edge d * I.card :=
  @Reflected.cover_bound.{0, 0}

theorem cover_six :
    ∀ {α : Type} {ι : Type} (V : Finset α) (I : Finset ι) (B : ι → Finset α) {k t : ℕ},
      t + 1 ≤ V.card → k + 6 ≤ V.card → (∀ i ∈ I, (B i).card ≤ k) →
      (∀ T ⊆ V, T.card = t → ∃ i ∈ I, T ⊆ B i) →
      11466 * (t + 1) ≤ 2292 * V.card + 1529 * I.card :=
  @Reflected.cover_six.{0, 0}

theorem cover60 :
    ∀ {α : Type} {ι : Type} (V : Finset α) (I : Finset ι) (B : ι → Finset α),
      V.card = 60 → (∀ i ∈ I, (B i).card ≤ 54) →
      (∀ T ⊆ V, T.card = 19 → ∃ i ∈ I, T ⊆ B i) → 61 ≤ I.card :=
  @Reflected.cover60.{0, 0}

theorem indexed :
    ∀ {X : Type} {D : Type} [DecidableEq X] [DecidableEq D]
      (A : Finset D) (G : D → Finset X) (U : Finset X) {d : ℕ},
      4 ≤ d → (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d + 1) →
      ∃ S ⊆ A, (∀ p ∈ U, ∃ i ∈ S, p ∈ G i) ∧
        ((d : ℝ) + 1) * S.card ≤ Reflected.vertex d * A.card + Reflected.edge d * U.card :=
  @Reflected.indexed.{0, 0}

theorem capped :
    ∀ {X : Type} {D : Type} [DecidableEq X] [DecidableEq D]
      (A : Finset D) (G : D → Finset X) (U : Finset X) {d : ℕ},
      4 ≤ d → (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d + 1) →
      (∀ i ∈ A, (G i ∩ U).card ≤ d) →
      ((d : ℝ) + 1) * ((A.image G).coveringNum U : ℝ) ≤
        Reflected.vertex d * A.card + Reflected.edge d * U.card :=
  @Reflected.capped.{0, 0}

theorem incidence :
    ∀ {X : Type} {D : Type} [DecidableEq X] {A : Finset D} {G : D → Finset X}
      {U : Finset X} {d : ℕ}, 4 ≤ d →
      (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = d + 1) →
      (∀ i ∈ A, (G i ∩ U).card ≤ d) →
      (d + 1) * U.card ≤ (d - 1) * A.card + (A.filter fun i => (G i ∩ U).card = d).card :=
  @Reflected.incidence.{0, 0}

theorem residual :
    ∀ {X : Type} {D : Type} [DecidableEq X] {A H : Finset D} {G : D → Finset X}
      {U : Finset X} {x : D → ℝ} {d : ℕ}, 4 ≤ d → (∀ i ∈ A, 0 ≤ x i) →
      (∀ p ∈ U, (∑ i ∈ A, if p ∈ G i then x i else 0) = 1) →
      ((d : ℝ) + 1) * (∑ i ∈ A, x i) = (A.card : ℝ) → H ⊆ A →
      (∀ i ∈ H, (G i ∩ U).card = d ∧ ((d : ℝ) + 1) * x i = 2) →
      ∃ T ⊆ H, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (G i ∩ U) (G j ∩ U)) ∧
        2 * H.card + d * T.card ≤ (d * d + 2) * T.card ∧
        ((d : ℝ) + 1) * ((A.image G).coveringNum U : ℝ) +
          (2 * CriticalJoin.Lines.a d + ((d : ℝ) + 1) * CriticalJoin.Lines.b d * d -
            ((d : ℝ) + 1)) * T.card ≤
          CriticalJoin.Lines.a d * A.card + ((d : ℝ) + 1) * CriticalJoin.Lines.b d * U.card :=
  @Reflected.residual.{0, 0}

theorem weigh :
    ∀ {X : Type} {D : Type} [DecidableEq X] [DecidableEq D]
      (A : Finset D) (G : D → Finset X) (U : Finset X) {d h : ℕ},
      0 < d → 0 < h → (∀ p ∈ U, (A.filter fun i => p ∈ G i).card = h) →
      ∃ x : D → ℝ, (∀ i ∈ A, 0 ≤ x i) ∧
        (∀ p ∈ U, (∑ i ∈ A, if p ∈ G i then x i else 0) = 1) ∧
        (∑ i ∈ A, x i) = (A.card : ℝ) / h ∧
        (A.filter fun i => (G i ∩ U).card = d).card ≤
          U.card + 2 * (A.filter fun i => (G i ∩ U).card = d ∧ x i = 2 / (h : ℝ)).card :=
  @RoundReflect.weigh.{0, 0}

end Paper053

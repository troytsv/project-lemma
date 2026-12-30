import Paper042

/-!
# Problem 042 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Paper042.affine_ids`. -/
def claim_affine_ids : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] (A : Finset D) (G : D → Finset X) (U : Finset X) (w : D →
    ℝ), (∀ j ∈ A, 0 ≤ w j) → (∀ y ∈ U, 1 ≤ ∑ j ∈ A, if y ∈ G j then w j else 0) → ∃ S ⊆ A, (∀ y ∈ U,
    ∃ j ∈ S, y ∈ G j) ∧ (∀ T ⊆ A, (∀ y ∈ U, ∃ j ∈ T, y ∈ G j) → S.card ≤ T.card) ∧ ∀ i : ℕ, 4 ≤ i →
    (S.card : ℝ) ≤ CriticalJoin.Lines.a i * (∑ j ∈ A, w j) + CriticalJoin.Lines.b i * U.card

/-- Proof: `CriticalJoin.Lines.parameters`. -/
def claim_parameters : Prop :=
  CriticalJoin.Lines.a 4 = 20/21 ∧ CriticalJoin.Lines.b 4 = 4/21 ∧ CriticalJoin.Lines.f 4 = 12/7 ∧
    (∀ j : ℕ, 4 ≤ j → 0 < CriticalJoin.Lines.a j ∧ 0 < CriticalJoin.Lines.b j ∧ CriticalJoin.Lines.a
    j = (j : ℝ) - (j : ℝ)^2 * CriticalJoin.Lines.b j) ∧ ∀ j : ℕ, 5 ≤ j → CriticalJoin.Lines.b j =
    ((j : ℝ) - CriticalJoin.Lines.f (j-1)) / ((j : ℝ)^2 - j + 1) ∧ CriticalJoin.Lines.f j =
    CriticalJoin.Lines.f (j-1) + CriticalJoin.Lines.b j ∧ CriticalJoin.Lines.a j =
    CriticalJoin.Lines.f j - (j : ℝ) * CriticalJoin.Lines.b j ∧ CriticalJoin.Lines.b j <
    CriticalJoin.Lines.b (j-1) ∧ ∀ x y : ℝ, (CriticalJoin.Lines.a (j-1)*x + CriticalJoin.Lines.b
    (j-1)*y) - (CriticalJoin.Lines.a j*x + CriticalJoin.Lines.b j*y) = (CriticalJoin.Lines.b (j-1) -
    CriticalJoin.Lines.b j) * (y - ((j : ℝ)-1)*x)

/-- Proof: `CriticalJoin.Lines.first_three`. -/
def claim_first_three : Prop :=
  CriticalJoin.Lines.a 4 = 20/21 ∧ CriticalJoin.Lines.b 4 = 4/21 ∧ CriticalJoin.Lines.a 5 = 160/147
    ∧ CriticalJoin.Lines.b 5 = 23/147 ∧ CriticalJoin.Lines.a 6 = 5490/4557 ∧ CriticalJoin.Lines.b 6
    = 607/4557

/-- Proof: `Paper042.rank21`. -/
def claim_rank21 : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] {B : Finset D} {H : D → Finset X} {V : Finset X} {z : D →
    ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, 1 ≤ ∑ j ∈ B, if p ∈ H j then z j else 0) → 21 * ((B.image
    H).coveringNum V : ℝ) ≤ 20 * (∑ j ∈ B, z j) + 4 * (V.card : ℝ)

/-- Proof: `Paper042.original21`. -/
def claim_original21 : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq X] {B : Finset D} {H : D → Finset X} {V : Finset X} {z : D →
    ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, 1 ≤ ∑ j ∈ B, if p ∈ H j then z j else 0) → ∃ S ⊆ B, (∀ p ∈ V,
    ∃ j ∈ S, p ∈ H j) ∧ (∀ j ∈ S, (H j ∩ V).Nonempty) ∧ (∀ L ⊆ B, (∀ p ∈ V, ∃ j ∈ L, p ∈ H j) →
    S.card ≤ L.card) ∧ 21 * (S.card : ℝ) ≤ 20 * (∑ j ∈ B, z j) + 4 * (V.card : ℝ)

/-- Proof: `Paper042.schedule21`. -/
def claim_schedule21 : Prop :=
  ∀ {X : Type} {D : Type} (A : Finset D) (E : Finset X) (b : X → Finset D) {r k : ℕ}, 1 ≤ r → r ≤ k
    → k < A.card → (∀ j ∈ E, b j ⊆ A ∧ (b j).card = k) → (∀ Y ⊆ A, Y.card = r → ∃ j ∈ E, Y ⊆ b j) →
    21 * (A.card - k) * (r + 1) ≤ 20 * A.card + 4 * E.card * (A.card - k)

/-- Proof: `Paper042.schedule21_on`. -/
def claim_schedule21_on : Prop :=
  ∀ {X : Type} {D : Type} [DecidableEq D] (A : Finset D) (E : Finset X) (b : X → Finset D) {r k :
    ℕ}, 1 ≤ r → r ≤ k → k < A.card → (∀ j ∈ E, (b j ∩ A).card = k) → (∀ Y ⊆ A, Y.card = r → ∃ j ∈ E,
    Y ⊆ b j) → 21 * (A.card - k) * (r + 1) ≤ 20 * A.card + 4 * E.card * (A.card - k)

/-- Proof: `Paper042.exact_line`. -/
def claim_exact_line : Prop :=
  ∀ {X : Type} {Y : Type} [DecidableEq X] {q : ℕ}, 4 ≤ q → ∀ {B : Finset Y} {H : Y → Finset X} {V :
    Finset X} {z : Y → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, (∑ j ∈ B, if p ∈ H j then z j else 0) = 1)
    → ((B.image H).coveringNum V : ℝ) ≤ CriticalJoin.Lines.a q * (∑ j ∈ B, z j) +
    CriticalJoin.Lines.b q * (V.card : ℝ)

/-- Proof: `Paper042.rank_line`. -/
def claim_rank_line : Prop :=
  ∀ {X : Type} {Y : Type} [DecidableEq X] {q : ℕ}, 4 ≤ q → ∀ {B : Finset Y} {H : Y → Finset X} {V :
    Finset X} {z : Y → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, 1 ≤ ∑ j ∈ B, if p ∈ H j then z j else 0) →
    ((B.image H).coveringNum V : ℝ) ≤ CriticalJoin.Lines.a q * (∑ j ∈ B, z j) + CriticalJoin.Lines.b
    q * (V.card : ℝ)

/-- Proof: `Paper042.line_surplus`. -/
def claim_line_surplus : Prop :=
  ∀ {X : Type} {Y : Type} [DecidableEq X] {q : ℕ}, 5 ≤ q → ∀ {B : Finset Y} {H : Y → Finset X} {V :
    Finset X} {z : Y → ℝ}, (∀ j ∈ B, 0 < z j) → (∀ p ∈ V, (∑ j ∈ B, if p ∈ H j then z j else 0) = 1)
    → (∀ j ∈ B, 0 < (H j ∩ V).card) → (∀ j ∈ B, CriticalJoin.Lines.a q * z j + CriticalJoin.Lines.b
    q * ((H j ∩ V).card : ℝ) ≤ 1) → ((B.image H).coveringNum V : ℝ) + ((1 - (q : ℝ) *
    CriticalJoin.Lines.b q) / ((q : ℝ)^2 - q + 1)) * ((V.card : ℝ) - (B.card : ℝ)) ≤
    CriticalJoin.Lines.a q * (∑ j ∈ B, z j) + CriticalJoin.Lines.b q * (V.card : ℝ)

/-- Proof: `Paper042.transversal`. -/
def claim_transversal : Prop :=
  ∀ {X : Type} {Y : Type} (P : Finset X) (M : Finset Y) (B : Y → Finset X) {s : ℕ}, 1 ≤ s → (∀ j ∈
    M, s ≤ (@Finset.filter X (fun x => x ∈ B j) (fun x => @Finset.decidableMem X
    (Classical.typeDecidableEq X) x (B j)) P).card) → ∃ J ⊆ P, (∀ j ∈ M, ∃ x ∈ J, x ∈ B j) ∧ (∀ K ⊆
    P, (∀ j ∈ M, ∃ x ∈ K, x ∈ B j) → J.card ≤ K.card) ∧ 21*s*J.card ≤ 20*P.card + 4*s*M.card ∧ ((∀ x
    ∈ P, (@Finset.filter Y (fun j => x ∈ B j) (fun j => @Finset.decidableMem X
    (Classical.typeDecidableEq X) x (B j)) M).card ≤ 4) → 7*s*J.card ≤ 12*P.card)

/-- Proof: `Paper042.degree_four`. -/
def claim_degree_four : Prop :=
  ∀ {X : Type} {Y : Type} (P : Finset X) (M : Finset Y) (B : Y → Finset X) {s : ℕ}, 1 ≤ s → (∀ j ∈
    M, B j ⊆ P ∧ s ≤ (B j).card) → (∀ x ∈ P, (@Finset.filter Y (fun j => x ∈ B j) (fun j =>
    @Finset.decidableMem X (Classical.typeDecidableEq X) x (B j)) M).card ≤ 4) → ∃ J ⊆ P, (∀ j ∈ M,
    ∃ x ∈ J, x ∈ B j) ∧ (∀ K ⊆ P, (∀ j ∈ M, ∃ x ∈ K, x ∈ B j) → J.card ≤ K.card) ∧ 21*s*J.card ≤
    20*P.card + 4*s*M.card ∧ 7*s*J.card ≤ 12*P.card

/-- Proof: `Paper042.count_mass`. -/
def claim_count_mass : Prop :=
  ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z : Y →
    ℝ}, ∀ {d : ℕ}, (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j else 0) → (∀ j ∈
    B, (H j ∩ P).card ≤ d) → (P.card : ℝ) ≤ (d : ℝ) * ∑ j ∈ B, z j

/-- Proof: `Paper042.minimum_four`. -/
def claim_minimum_four : Prop :=
  ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z : Y →
    ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j else 0) → (∀ j ∈ B, (H j ∩
    P).card ≤ 4) → ∃ C ⊆ B, (∀ x ∈ P, ∃ j ∈ C, x ∈ H j) ∧ (∀ D ⊆ B, (∀ x ∈ P, ∃ j ∈ D, x ∈ H j) →
    C.card ≤ D.card) ∧ 7 * (C.card : ℝ) ≤ 12 * ∑ j ∈ B, z j

/-- Proof: `Paper042.cover_four`. -/
def claim_cover_four : Prop :=
  ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z : Y →
    ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j else 0) → (∀ j ∈ B, (H j ∩
    P).card ≤ 4) → 7 * ((B.image H).coveringNum P : ℝ) ≤ 12 * ∑ j ∈ B, z j

/-- Proof: `Paper042.cover_rank`. -/
def claim_cover_rank : Prop :=
  ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z : Y →
    ℝ}, ∀ {d : ℕ}, 4 ≤ d → (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j else 0) →
    (∀ j ∈ B, (H j ∩ P).card ≤ d) → ((B.image H).coveringNum P : ℝ) ≤ CriticalJoin.Lines.f d * ∑ j ∈
    B, z j

/-- Proof: `CriticalJoin.Uniform.sharp_cover`. -/
def claim_sharp_cover : Prop :=
  ∃ H : Fin 7 → Finset (Fin 7), Function.Injective H ∧ (∀ i, (H i).card = 4) ∧ (∀ x,
    (Finset.univ.filter fun j => x ∈ H j).card = 4) ∧ (Finset.univ.image H).coveringNum Finset.univ
    = 3 ∧ (∃ B : Finset (Fin 7), B.card = 3 ∧ (∀ x, ∃ j ∈ B, x ∈ H j) ∧ ∀ D : Finset (Fin 7), (∀ x,
    ∃ j ∈ D, x ∈ H j) → B.card ≤ D.card) ∧ (∀ x, (∑ j, if x ∈ H j then (1 : ℝ)/4 else 0) = 1) ∧ (∑
    _j : Fin 7, (1 : ℝ)/4) = 7/4 ∧ ∀ z : Fin 7 → ℝ, (∀ j, 0 ≤ z j) → (∀ x, 1 ≤ ∑ j, if x ∈ H j then
    z j else 0) → (7 : ℝ)/4 ≤ ∑ j, z j

/-- Proof: `CriticalJoin.Uniform.sharp_transversal`. -/
def claim_sharp_transversal : Prop :=
  ∀ d : ℕ, 1 ≤ d → 4 ∣ d → ∃ (P : Finset (Fin 7 × ℕ)) (B : Fin 7 → Finset (Fin 7 × ℕ)),
    Function.Injective B ∧ 4*P.card = 7*d ∧ (∀ j, B j ⊆ P ∧ (B j).card = d) ∧ (∀ x ∈ P,
    (Finset.univ.filter fun j => x ∈ B j).card = 4) ∧ ∃ J ⊆ P, J.card = 3 ∧ (∀ j, ∃ x ∈ J, x ∈ B j)
    ∧ (∀ D ⊆ P, (∀ j, ∃ x ∈ D, x ∈ B j) → J.card ≤ D.card) ∧ 21*d*J.card = 20*P.card + 4*d*7 ∧
    7*d*J.card = 12*P.card

/-- Proof: `Paper042.regular_bound`. -/
def claim_regular_bound : Prop :=
  ∀ {X : Type} [DecidableEq X] (U : Finset X) (B : Finset (Finset X)) {r : ℕ}, 0 < r → (∀ A ∈ B, A ⊆
    U ∧ A.card = 4) → (∀ x ∈ U, (B.filter fun A => x ∈ A).card = r) → 7 * B.coveringNum U ≤ 3 *
    U.card

/-- Proof: `CriticalJoin.Uniform.regular_copies`. -/
def claim_regular_copies : Prop :=
  ∀ m : ℕ, ∃ (U : Finset (ℕ × Fin 7)) (B : Finset (Finset (ℕ × Fin 7))), U = Finset.range m ×ˢ
    Finset.univ ∧ B = U.image CriticalJoin.Uniform.tile ∧ U.card = 7*m ∧ B.card = 7*m ∧ (∀ A ∈ B, A
    ⊆ U ∧ A.card = 4) ∧ (∀ p ∈ U, (B.filter fun A => p ∈ A).card = 4) ∧ B.coveringNum U = 3*m

/-- Proof: `CriticalJoin.Uniform.regular_tail`. -/
def claim_regular_tail : Prop :=
  ∀ n : ℕ, IsGreatest {y : ℝ | ∃ (U : Finset (ℕ × Fin 7)) (B : Finset (Finset (ℕ × Fin 7))), n <
    U.card ∧ (∀ A ∈ B, A ⊆ U ∧ A.card = 4) ∧ (∃ r : ℕ, 0 < r ∧ ∀ x ∈ U, (B.filter fun A => x ∈
    A).card = r) ∧ y = 4 * (B.coveringNum U : ℝ) / U.card} (12/7)

/-- Proof: `Paper042.meeting_line`. -/
def claim_meeting_line : Prop :=
  ∀ {α : Type} {ι : Type} {k t r : ℕ}, 4 ≤ r → ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), 1
    ≤ t → t ≤ k → k < P.card → (∀ q ∈ M, B q ⊆ P ∧ (B q).card = k) → (∀ T ⊆ P, T.card = t → ∃ q ∈ M,
    T ⊆ B q) → ((t : ℝ)+1) * ((P.card : ℝ) - k) ≤ CriticalJoin.Lines.a r * (P.card : ℝ) +
    CriticalJoin.Lines.b r * M.card * ((P.card : ℝ) - k)

/-- Proof: `CriticalJoin.Links.roundUp_le`. -/
def claim_round_up_le : Prop :=
  ∀ {v k z : ℕ}, 0 < k → ∀ m : ℕ, ((v*z+k-1)/k ≤ m ↔ v*z ≤ k*m)

/-- Proof: `Paper042.point_count`. -/
def claim_point_count : Prop :=
  ∀ {α : Type} {ι : Type} {k t z : ℕ} (P : Finset ι) (M : Finset α) (B : α → Finset ι), 1 ≤ t → (∀ q
    ∈ M, B q ⊆ P ∧ (B q).card = k) → (∀ T ⊆ P, T.card = t → ∃ q ∈ M, T ⊆ B q) →
    CriticalJoin.Links.Lower α ι (P.card - 1) (k-1) (t-1) z → P.card * z ≤ k * M.card

/-- Proof: `Paper042.point`. -/
def claim_point : Prop :=
  ∀ {α : Type} {ι : Type} {v k t z : ℕ}, 1 ≤ t → t ≤ k → CriticalJoin.Links.Lower α ι (v-1) (k-1)
    (t-1) z → CriticalJoin.Links.Lower α ι v k t ((v*z+k-1)/k)

/-- Proof: `Paper042.iterate`. -/
def claim_iterate : Prop :=
  ∀ {α : Type} {ι : Type} {v k t z : ℕ}, t ≤ k → CriticalJoin.Links.Lower α ι v k t z → ∀ d : ℕ,
    CriticalJoin.Links.Lower α ι (v+d) (k+d) (t+d) (CriticalJoin.Links.rise v k z d)

/-- Proof: `CriticalJoin.Links.low_le`. -/
def claim_low_le : Prop :=
  ∀ s i : ℕ, (CriticalJoin.Links.low s i : ℝ) ≤ CriticalJoin.Lines.b (i+4) * s

/-- Proof: `Paper042.from_line`. -/
def claim_from_line : Prop :=
  ∀ {α : Type} {ι : Type} {s r v k t z : ℕ}, 4 ≤ r → 1 ≤ t → t ≤ k → k < v → CriticalJoin.Links.Pass
    s r v k t z → ∀ d : ℕ, CriticalJoin.Links.Lower α ι (v+d) (k+d) (t+d) (CriticalJoin.Links.rise v
    k (z+1) d)

/-- Proof: `Paper042.meeting105`. -/
def claim_meeting105 : Prop :=
  ∀ {α : Type} {ι : Type}, ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), P.card = 2000 → (∀ q
    ∈ M, B q ⊆ P ∧ (B q).card = 1900) → (∀ T ⊆ P, T.card = 37 → ∃ q ∈ M, T ⊆ B q) → 105 ≤ M.card

/-- Proof: `Paper042.meeting3744`. -/
def claim_meeting3744 : Prop :=
  ∀ {α : Type} {ι : Type}, ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), P.card = 2000 → (∀ q
    ∈ M, B q ⊆ P ∧ (B q).card = 1900) → (∀ T ⊆ P, T.card = 100 → ∃ q ∈ M, T ⊆ B q) → 3744 ≤ M.card

/-- Proof: `Paper042.schedule3063`. -/
def claim_schedule3063 : Prop :=
  ∀ {α : Type} {ι : Type}, ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), P.card = 2000 → (∀ q
    ∈ M, B q ⊆ P ∧ (B q).card = 1900) → (∀ T ⊆ P, T.card = 100 → ∃ q ∈ M, T ⊆ B q) → 3063 ≤ M.card

/-- Proof: `Paper042.direct32`. -/
def claim_direct32 : Prop :=
  ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i ∈
    I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 24 → ∃ i ∈ I, T ⊆ H i) → 32 ≤ I.card

/-- Proof: `Paper042.direct42`. -/
def claim_direct42 : Prop :=
  ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i ∈
    I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 26 → ∃ i ∈ I, T ⊆ H i) → 42 ≤ I.card

/-- Proof: `Paper042.direct100`. -/
def claim_direct100 : Prop :=
  ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i ∈
    I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 37 → ∃ i ∈ I, T ⊆ H i) → 100 ≤ I.card

/-- Proof: `Paper042.direct104`. -/
def claim_direct104 : Prop :=
  ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i ∈
    I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 37 → ∃ i ∈ I, T ⊆ H i) → 104 ≤ I.card

/-- Proof: `Paper042.direct1023`. -/
def claim_direct1023 : Prop :=
  ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 1975 → (∀ i ∈
    I, H i ⊆ U ∧ (H i).card = 1875) → (∀ T ⊆ U, T.card = 75 → ∃ i ∈ I, T ⊆ H i) → 1023 ≤ I.card

/-- Proof: `Paper042.direct3630`. -/
def claim_direct3630 : Prop :=
  ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i ∈
    I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 100 → ∃ i ∈ I, T ⊆ H i) → 3630 ≤ I.card

/-- Proof: `Paper042.direct10`. -/
def claim_direct10 : Prop :=
  ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 13 → (∀ i ∈ I,
    H i ⊆ U ∧ (H i).card = 9) → (∀ T ⊆ U, T.card = 4 → ∃ i ∈ I, T ⊆ H i) → 10 ≤ I.card

/-- Proof: `CriticalJoin.Links.scales`. -/
def claim_scales : Prop :=
  CriticalJoin.Links.Pass 21 4 13 9 4 9 ∧ ¬ CriticalJoin.Links.Pass 21 4 13 9 4 10 ∧
    CriticalJoin.Links.Pass 1000000000000 4 13 9 4 9 ∧ ¬ CriticalJoin.Links.Pass 1000000000000 4 13
    9 4 10 ∧ CriticalJoin.Links.low 1000000000000 48 = 18155122580 ∧ CriticalJoin.Links.rise 1975
    1875 1023 25 = 3744

end RefereeStatement

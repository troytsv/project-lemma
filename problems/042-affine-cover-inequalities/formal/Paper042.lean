import AffineConsequences
import RegularFour
import SevenCopies
import UniformHit

/- The portable statement reader uses Type. The verification suite also checks the
   independently stated original propositions at every universe level. -/
namespace Paper042
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem affine_ids :
    ∀ {X : Type} {D : Type} [DecidableEq X] (A : Finset D) (G : D → Finset X) (U : Finset X) (w :
    D → ℝ), (∀ j ∈ A, 0 ≤ w j) → (∀ y ∈ U, 1 ≤ ∑ j ∈ A, if y ∈ G j then w j else 0) → ∃ S ⊆ A, (∀
    y ∈ U, ∃ j ∈ S, y ∈ G j) ∧ (∀ T ⊆ A, (∀ y ∈ U, ∃ j ∈ T, y ∈ G j) → S.card ≤ T.card) ∧ ∀ i : ℕ,
    4 ≤ i → (S.card : ℝ) ≤ CriticalJoin.Lines.a i * (∑ j ∈ A, w j) + CriticalJoin.Lines.b i *
    U.card :=
  @CriticalJoin.Lines.affine_ids.{0, 0}

theorem rank21 :
    ∀ {X : Type} {D : Type} [DecidableEq X] {B : Finset D} {H : D → Finset X} {V : Finset X} {z :
    D → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, 1 ≤ ∑ j ∈ B, if p ∈ H j then z j else 0) → 21 *
    ((B.image H).coveringNum V : ℝ) ≤ 20 * (∑ j ∈ B, z j) + 4 * (V.card : ℝ) :=
  @CriticalJoin.Greedy.rank21.{0, 0}

theorem original21 :
    ∀ {X : Type} {D : Type} [DecidableEq X] {B : Finset D} {H : D → Finset X} {V : Finset X} {z :
    D → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, 1 ≤ ∑ j ∈ B, if p ∈ H j then z j else 0) → ∃ S ⊆ B, (∀
    p ∈ V, ∃ j ∈ S, p ∈ H j) ∧ (∀ j ∈ S, (H j ∩ V).Nonempty) ∧ (∀ L ⊆ B, (∀ p ∈ V, ∃ j ∈ L, p ∈ H
    j) → S.card ≤ L.card) ∧ 21 * (S.card : ℝ) ≤ 20 * (∑ j ∈ B, z j) + 4 * (V.card : ℝ) :=
  @CriticalJoin.Greedy.original21.{0, 0}

theorem schedule21 :
    ∀ {X : Type} {D : Type} (A : Finset D) (E : Finset X) (b : X → Finset D) {r k : ℕ}, 1 ≤ r → r
    ≤ k → k < A.card → (∀ j ∈ E, b j ⊆ A ∧ (b j).card = k) → (∀ Y ⊆ A, Y.card = r → ∃ j ∈ E, Y ⊆ b
    j) → 21 * (A.card - k) * (r + 1) ≤ 20 * A.card + 4 * E.card * (A.card - k) :=
  @CriticalJoin.Greedy.schedule21.{0, 0}

theorem schedule21_on :
    ∀ {X : Type} {D : Type} [DecidableEq D] (A : Finset D) (E : Finset X) (b : X → Finset D) {r k
    : ℕ}, 1 ≤ r → r ≤ k → k < A.card → (∀ j ∈ E, (b j ∩ A).card = k) → (∀ Y ⊆ A, Y.card = r → ∃ j
    ∈ E, Y ⊆ b j) → 21 * (A.card - k) * (r + 1) ≤ 20 * A.card + 4 * E.card * (A.card - k) :=
  @CriticalJoin.Greedy.schedule21_on.{0, 0}

theorem exact_line :
    ∀ {X : Type} {Y : Type} [DecidableEq X] {q : ℕ}, 4 ≤ q → ∀ {B : Finset Y} {H : Y → Finset X}
    {V : Finset X} {z : Y → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, (∑ j ∈ B, if p ∈ H j then z j else
    0) = 1) → ((B.image H).coveringNum V : ℝ) ≤ CriticalJoin.Lines.a q * (∑ j ∈ B, z j) +
    CriticalJoin.Lines.b q * (V.card : ℝ) :=
  @CriticalJoin.Lines.exact_line.{0, 0}

theorem rank_line :
    ∀ {X : Type} {Y : Type} [DecidableEq X] {q : ℕ}, 4 ≤ q → ∀ {B : Finset Y} {H : Y → Finset X}
    {V : Finset X} {z : Y → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ p ∈ V, 1 ≤ ∑ j ∈ B, if p ∈ H j then z j
    else 0) → ((B.image H).coveringNum V : ℝ) ≤ CriticalJoin.Lines.a q * (∑ j ∈ B, z j) +
    CriticalJoin.Lines.b q * (V.card : ℝ) :=
  @CriticalJoin.Lines.rank_line.{0, 0}

theorem line_surplus :
    ∀ {X : Type} {Y : Type} [DecidableEq X] {q : ℕ}, 5 ≤ q → ∀ {B : Finset Y} {H : Y → Finset X}
    {V : Finset X} {z : Y → ℝ}, (∀ j ∈ B, 0 < z j) → (∀ p ∈ V, (∑ j ∈ B, if p ∈ H j then z j else
    0) = 1) → (∀ j ∈ B, 0 < (H j ∩ V).card) → (∀ j ∈ B, CriticalJoin.Lines.a q * z j +
    CriticalJoin.Lines.b q * ((H j ∩ V).card : ℝ) ≤ 1) → ((B.image H).coveringNum V : ℝ) + ((1 -
    (q : ℝ) * CriticalJoin.Lines.b q) / ((q : ℝ)^2 - q + 1)) * ((V.card : ℝ) - (B.card : ℝ)) ≤
    CriticalJoin.Lines.a q * (∑ j ∈ B, z j) + CriticalJoin.Lines.b q * (V.card : ℝ) :=
  @CriticalJoin.Lines.line_surplus.{0, 0}

theorem transversal :
    ∀ {X : Type} {Y : Type} (P : Finset X) (M : Finset Y) (B : Y → Finset X) {s : ℕ}, 1 ≤ s → (∀ j
    ∈ M, s ≤ (@Finset.filter X (fun x => x ∈ B j) (fun x => @Finset.decidableMem X
    (Classical.typeDecidableEq X) x (B j)) P).card) → ∃ J ⊆ P, (∀ j ∈ M, ∃ x ∈ J, x ∈ B j) ∧ (∀ K
    ⊆ P, (∀ j ∈ M, ∃ x ∈ K, x ∈ B j) → J.card ≤ K.card) ∧ 21*s*J.card ≤ 20*P.card + 4*s*M.card ∧
    ((∀ x ∈ P, (@Finset.filter Y (fun j => x ∈ B j) (fun j => @Finset.decidableMem X
    (Classical.typeDecidableEq X) x (B j)) M).card ≤ 4) → 7*s*J.card ≤ 12*P.card) :=
  @CriticalJoin.Uniform.transversal.{0, 0}

theorem degree_four :
    ∀ {X : Type} {Y : Type} (P : Finset X) (M : Finset Y) (B : Y → Finset X) {s : ℕ}, 1 ≤ s → (∀ j
    ∈ M, B j ⊆ P ∧ s ≤ (B j).card) → (∀ x ∈ P, (@Finset.filter Y (fun j => x ∈ B j) (fun j =>
    @Finset.decidableMem X (Classical.typeDecidableEq X) x (B j)) M).card ≤ 4) → ∃ J ⊆ P, (∀ j ∈
    M, ∃ x ∈ J, x ∈ B j) ∧ (∀ K ⊆ P, (∀ j ∈ M, ∃ x ∈ K, x ∈ B j) → J.card ≤ K.card) ∧ 21*s*J.card
    ≤ 20*P.card + 4*s*M.card ∧ 7*s*J.card ≤ 12*P.card :=
  @CriticalJoin.Uniform.degree_four.{0, 0}

theorem count_mass :
    ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z :
    Y → ℝ}, ∀ {d : ℕ}, (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j else 0) →
    (∀ j ∈ B, (H j ∩ P).card ≤ d) → (P.card : ℝ) ≤ (d : ℝ) * ∑ j ∈ B, z j :=
  @CriticalJoin.Uniform.count_mass.{0, 0}

theorem minimum_four :
    ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z :
    Y → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j else 0) → (∀ j ∈ B, (H
    j ∩ P).card ≤ 4) → ∃ C ⊆ B, (∀ x ∈ P, ∃ j ∈ C, x ∈ H j) ∧ (∀ D ⊆ B, (∀ x ∈ P, ∃ j ∈ D, x ∈ H
    j) → C.card ≤ D.card) ∧ 7 * (C.card : ℝ) ≤ 12 * ∑ j ∈ B, z j :=
  @CriticalJoin.Uniform.minimum_four.{0, 0}

theorem cover_four :
    ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z :
    Y → ℝ}, (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j else 0) → (∀ j ∈ B, (H
    j ∩ P).card ≤ 4) → 7 * ((B.image H).coveringNum P : ℝ) ≤ 12 * ∑ j ∈ B, z j :=
  @CriticalJoin.Uniform.cover_four.{0, 0}

theorem cover_rank :
    ∀ {X : Type} {Y : Type} [DecidableEq X] {B : Finset Y} {H : Y → Finset X} {P : Finset X} {z :
    Y → ℝ}, ∀ {d : ℕ}, 4 ≤ d → (∀ j ∈ B, 0 ≤ z j) → (∀ x ∈ P, 1 ≤ ∑ j ∈ B, if x ∈ H j then z j
    else 0) → (∀ j ∈ B, (H j ∩ P).card ≤ d) → ((B.image H).coveringNum P : ℝ) ≤
    CriticalJoin.Lines.f d * ∑ j ∈ B, z j :=
  @CriticalJoin.Uniform.cover_rank.{0, 0}

theorem regular_bound :
    ∀ {X : Type} [DecidableEq X] (U : Finset X) (B : Finset (Finset X)) {r : ℕ}, 0 < r → (∀ A ∈ B,
    A ⊆ U ∧ A.card = 4) → (∀ x ∈ U, (B.filter fun A => x ∈ A).card = r) → 7 * B.coveringNum U ≤ 3
    * U.card :=
  @CriticalJoin.Uniform.regular_bound.{0}

theorem meeting_line :
    ∀ {α : Type} {ι : Type} {k t r : ℕ}, 4 ≤ r → ∀ (P : Finset ι) (M : Finset α) (B : α → Finset
    ι), 1 ≤ t → t ≤ k → k < P.card → (∀ q ∈ M, B q ⊆ P ∧ (B q).card = k) → (∀ T ⊆ P, T.card = t →
    ∃ q ∈ M, T ⊆ B q) → ((t : ℝ)+1) * ((P.card : ℝ) - k) ≤ CriticalJoin.Lines.a r * (P.card : ℝ) +
    CriticalJoin.Lines.b r * M.card * ((P.card : ℝ) - k) :=
  @CriticalJoin.Links.meeting_line.{0, 0}

theorem point_count :
    ∀ {α : Type} {ι : Type} {k t z : ℕ} (P : Finset ι) (M : Finset α) (B : α → Finset ι), 1 ≤ t →
    (∀ q ∈ M, B q ⊆ P ∧ (B q).card = k) → (∀ T ⊆ P, T.card = t → ∃ q ∈ M, T ⊆ B q) →
    CriticalJoin.Links.Lower α ι (P.card - 1) (k-1) (t-1) z → P.card * z ≤ k * M.card :=
  @CriticalJoin.Links.point_count.{0, 0}

theorem point :
    ∀ {α : Type} {ι : Type} {v k t z : ℕ}, 1 ≤ t → t ≤ k → CriticalJoin.Links.Lower α ι (v-1)
    (k-1) (t-1) z → CriticalJoin.Links.Lower α ι v k t ((v*z+k-1)/k) :=
  @CriticalJoin.Links.point.{0, 0}

theorem iterate :
    ∀ {α : Type} {ι : Type} {v k t z : ℕ}, t ≤ k → CriticalJoin.Links.Lower α ι v k t z → ∀ d : ℕ,
    CriticalJoin.Links.Lower α ι (v+d) (k+d) (t+d) (CriticalJoin.Links.rise v k z d) :=
  @CriticalJoin.Links.iterate.{0, 0}

theorem from_line :
    ∀ {α : Type} {ι : Type} {s r v k t z : ℕ}, 4 ≤ r → 1 ≤ t → t ≤ k → k < v →
    CriticalJoin.Links.Pass s r v k t z → ∀ d : ℕ, CriticalJoin.Links.Lower α ι (v+d) (k+d) (t+d)
    (CriticalJoin.Links.rise v k (z+1) d) :=
  @CriticalJoin.Links.from_line.{0, 0}

theorem meeting105 :
    ∀ {α : Type} {ι : Type}, ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), P.card = 2000 →
    (∀ q ∈ M, B q ⊆ P ∧ (B q).card = 1900) → (∀ T ⊆ P, T.card = 37 → ∃ q ∈ M, T ⊆ B q) → 105 ≤
    M.card :=
  @CriticalJoin.Links.meeting105.{0, 0}

theorem meeting3744 :
    ∀ {α : Type} {ι : Type}, ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), P.card = 2000 →
    (∀ q ∈ M, B q ⊆ P ∧ (B q).card = 1900) → (∀ T ⊆ P, T.card = 100 → ∃ q ∈ M, T ⊆ B q) → 3744 ≤
    M.card :=
  @CriticalJoin.Links.meeting3744.{0, 0}

theorem schedule3063 :
    ∀ {α : Type} {ι : Type}, ∀ (P : Finset ι) (M : Finset α) (B : α → Finset ι), P.card = 2000 →
    (∀ q ∈ M, B q ⊆ P ∧ (B q).card = 1900) → (∀ T ⊆ P, T.card = 100 → ∃ q ∈ M, T ⊆ B q) → 3063 ≤
    M.card :=
  @CriticalJoin.Links.schedule3063.{0, 0}

theorem direct32 :
    ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i
    ∈ I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 24 → ∃ i ∈ I, T ⊆ H i) → 32 ≤ I.card :=
  @CriticalJoin.Links.direct32.{0, 0}

theorem direct42 :
    ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i
    ∈ I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 26 → ∃ i ∈ I, T ⊆ H i) → 42 ≤ I.card :=
  @CriticalJoin.Links.direct42.{0, 0}

theorem direct100 :
    ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i
    ∈ I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 37 → ∃ i ∈ I, T ⊆ H i) → 100 ≤ I.card :=
  @CriticalJoin.Links.direct100.{0, 0}

theorem direct104 :
    ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i
    ∈ I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 37 → ∃ i ∈ I, T ⊆ H i) → 104 ≤ I.card :=
  @CriticalJoin.Links.direct104.{0, 0}

theorem direct1023 :
    ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 1975 → (∀ i
    ∈ I, H i ⊆ U ∧ (H i).card = 1875) → (∀ T ⊆ U, T.card = 75 → ∃ i ∈ I, T ⊆ H i) → 1023 ≤ I.card :=
  @CriticalJoin.Links.direct1023.{0, 0}

theorem direct3630 :
    ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 2000 → (∀ i
    ∈ I, H i ⊆ U ∧ (H i).card = 1900) → (∀ T ⊆ U, T.card = 100 → ∃ i ∈ I, T ⊆ H i) → 3630 ≤ I.card :=
  @CriticalJoin.Links.direct3630.{0, 0}

theorem direct10 :
    ∀ {D : Type} {X : Type} (U : Finset X) (I : Finset D) (H : D → Finset X), U.card = 13 → (∀ i ∈
    I, H i ⊆ U ∧ (H i).card = 9) → (∀ T ⊆ U, T.card = 4 → ∃ i ∈ I, T ⊆ H i) → 10 ≤ I.card :=
  @CriticalJoin.Links.direct10.{0, 0}

end Paper042

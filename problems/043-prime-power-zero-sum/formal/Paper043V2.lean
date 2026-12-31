import Paper043
import TTPrinted

/-!
The shared referee checks these universe-zero specializations. A second
check compares the original polymorphic types in full and uses each proof
directly. The first eight claims keep their first-edition theorem names.
-/

namespace Paper043

theorem two_maps :
  ∀ {J : Type} [Fintype J] {H : Type} {L : Type}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
      Function.Surjective A →
      ((∀ x : Fin N → H, (∀ i, A (x i) ≠ 0) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) ↔
       2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N ∧
       ∀ z : H, p • B z = 0 → A z = 0) :=
  @TwoTests.two_maps.{0, 0, 0}

theorem second_moduli :
  ∀ {J : Type} [Fintype J] (p : ℕ), p.Prime →
    ∀ (a q : J → ℕ) (N : ℕ), (∀ j, 0 < q j) →
      ((∀ x : Fin N → J → ℤ,
        (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
          (∃ j, ¬ ((q j : ℤ) ∣ ∑ i ∈ S, x i j))) ↔
       2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N ∧
       ∀ j, 0 < a j → p * p ^ a j ∣ q j) :=
  @TwoTests.second_moduli.{0}

theorem mixed_squares :
  ∀ {J : Type} [Fintype J] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ),
      ((∀ x : Fin N → J → ℤ,
        (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
          (∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ S, x i j))) ↔
       2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N) :=
  @TwoTests.mixed_squares.{0}

theorem mixed_least :
  ∀ {J : Type} [Fintype J] (p : ℕ), p.Prime →
    ∀ a : J → ℕ, IsLeast {N : ℕ | 0 < N ∧ (∀ x : Fin N → J → ℤ,
      (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
      ∃ S : Finset (Fin N), S.Nonempty ∧
        (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
        (∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ S, x i j)))}
      (2 * (∑ j, (p ^ a j - 1)) + 1) :=
  @TwoTests.mixed_least.{0}

theorem avoiding_iff :
  ∀ {J : Type} [Fintype J] [DecidableEq J] {H : Type} {L : Type}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
      Function.Surjective A → (∀ z : H, p • B z = 0 → A z = 0) →
      ∀ v : Fin N → J → ℕ,
      ((∃ x : Fin N → H, (∀ i, A (x i) ≠ 0) ∧
        (∀ i j, ∃ c : ZMod (p ^ a j), A (x i) j = (p ^ v i j) • c) ∧
        ¬ ∃ S : Finset (Fin N), S.Nonempty ∧
          A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) ↔
       ∃ (T : Finset (Fin N)) (f : Fin N → J), ∀ j,
         (∑ i ∈ T.filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1 ∧
         (∑ i ∈ (Finset.univ \ T).filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1) :=
  @TwoTests.avoiding_iff.{0, 0, 0}

theorem positions :
  ∀ {J : Type} [Fintype J] [DecidableEq J] {H : Type} {L : Type}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
      Function.Surjective A → (∀ z : H, p • B z = 0 → A z = 0) →
      ∀ v : Fin N → J → ℕ,
      ((∀ x : Fin N → H, (∀ i, A (x i) ≠ 0) →
        (∀ i j, ∃ c : ZMod (p ^ a j), A (x i) j = (p ^ v i j) • c) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) ↔
       ¬ ∃ (T : Finset (Fin N)) (f : Fin N → J), ∀ j,
         (∑ i ∈ T.filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1 ∧
         (∑ i ∈ (Finset.univ \ T).filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1) :=
  @TwoTests.positions.{0, 0, 0}

theorem identity_cancellation :
  ∀ {G : Type} [AddCommGroup G] (p : ℕ) (N : ℕ) (b : Fin N → G) (T : Finset (Fin N)),
    (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
    (∀ V : Finset (Fin N),
      (∏ i ∈ V, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
      V.card ≤ T.card) →
    ∀ U ⊆ Finset.univ \ T,
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff (-(∑ i ∈ U, b i)) =
        (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ∧
      ∃ W ⊆ T, (∑ i ∈ W, b i) = -(∑ i ∈ U, b i) :=
  @TwoTests.identity_cancellation.{0}

theorem split_at_maximum :
  ∀ {J : Type} [Fintype J] {H : Type} {L : Type}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ)
    (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
    (∀ z : H, p • B z = 0 → A z = 0) →
    ∀ {N : ℕ} (x : Fin N → H), (∀ i, A (x i) ≠ 0) →
    (¬ ∃ S : Finset (Fin N), S.Nonempty ∧
      A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) →
    ∀ T : Finset (Fin N),
      (∏ i ∈ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
      (∀ V : Finset (Fin N),
        (∏ i ∈ V, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
        V.card ≤ T.card) →
      (∏ i ∈ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0 ∧
      (∏ i ∈ Finset.univ \ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0 :=
  @TwoTests.split_at_maximum.{0, 0, 0}

theorem split_avoiding :
  ∀ {J : Type} [Fintype J] {H : Type} {L : Type}
    [AddCommGroup H] [AddCommGroup L] (p : ℕ) [Fact p.Prime] (a : J → ℕ)
    (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
    (∀ z : H, p • B z = 0 → A z = 0) →
    ∀ {N : ℕ} (x : Fin N → H), (∀ i, A (x i) ≠ 0) →
    (¬ ∃ S : Finset (Fin N), S.Nonempty ∧
      A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) →
    ∃ T : Finset (Fin N), (∏ i ∈ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0 ∧
      (∏ i ∈ Finset.univ \ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0 :=
  by
    intro J finite H L groupH groupL
    exact @TwoTests.split_avoiding.{0, 0, 0} J H L groupH groupL finite

theorem one_side :
  ∀ {J : Type} [Fintype J] [DecidableEq J] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (b : Fin N → (j : J) → ZMod (p ^ a j))
      (v : Fin N → J → ℕ) (T : Finset (Fin N)),
      (∀ i, b i ≠ 0) →
      (∀ i j, ∃ c : ZMod (p ^ a j), b i j = (p ^ v i j) • c) →
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
      ∃ f : Fin N → J, ∀ j, (∑ i ∈ T.filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1 :=
  @TwoTests.one_side.{0}

theorem selected_cost :
  ∀ {J : Type} [Fintype J] [DecidableEq J] (p : ℕ), p.Prime →
    ∀ (a : J → ℕ) (N : ℕ) (b : Fin N → (j : J) → ZMod (p ^ a j))
      (v : Fin N → J → ℕ) (T : Finset (Fin N)),
      (∀ i ∈ T, ∀ j, ∃ c : ZMod (p ^ a j), b i j = (p ^ v i j) • c) →
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
      ∃ f : ↥T → J, ∀ j,
        (∑ i ∈ Finset.univ.filter (fun i : ↥T => f i = j), p ^ v i.val j) ≤ p ^ a j - 1 :=
  @TwoTests.selected_cost.{0}

end Paper043

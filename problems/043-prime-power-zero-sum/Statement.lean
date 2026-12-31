import Paper043V2

/-!
# Problem 043 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `PrimePowerSum.prime_power_least`. -/
def claim_least_length : Prop :=
  ∀ p a r : ℕ, Nat.Prime p → 0 < a → 0 < r →
    IsLeast {N : ℕ | 0 < N ∧ (∀ V : Fin N → Fin r → ℤ,
      (∀ i, ∃ j, ¬ (((p ^ a : ℕ) : ℤ) ∣ V i j)) →
      ∃ U : Finset (Fin N), U.Nonempty ∧
        (∀ j, ((p ^ a : ℕ) : ℤ) ∣ ∑ i ∈ U, V i j) ∧
        (∃ j, ¬ (((p ^ a : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ U, V i j)))}
      (2 * r * (p ^ a - 1) + 1)

/-- Proof: `PrimePowerSum.prime_power_iff`. -/
def claim_all_lengths : Prop :=
  ∀ p a r N : ℕ, Nat.Prime p → 0 < a → 0 < r →
    ((∀ V : Fin N → Fin r → ℤ,
      (∀ i, ∃ j, ¬ (((p ^ a : ℕ) : ℤ) ∣ V i j)) →
      ∃ U : Finset (Fin N), U.Nonempty ∧
        (∀ j, ((p ^ a : ℕ) : ℤ) ∣ ∑ i ∈ U, V i j) ∧
        (∃ j, ¬ (((p ^ a : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ U, V i j))) ↔ 2 * r * (p ^ a - 1) + 1 ≤ N)

/-- Proof: `PrimePowerSum.above`. -/
def claim_upper : Prop :=
  ∀ {r n N p a : ℕ} [Fact (Nat.Prime p)], n = p ^ a → 0 < r → 2 * (r * (n - 1)) < N →
    (∀ V : Fin N → Fin r → ℤ,
      (∀ i, ∃ j, ¬ ((n : ℤ) ∣ V i j)) →
      ∃ U : Finset (Fin N), U.Nonempty ∧
        (∀ j, (n : ℤ) ∣ ∑ i ∈ U, V i j) ∧
        (∃ j, ¬ ((n : ℤ) ^ 2 ∣ ∑ i ∈ U, V i j)))

/-- Proof: `PrimePowerSum.below`. -/
def claim_shorter : Prop :=
  ∀ {r n N : ℕ}, 1 < n → N ≤ 2 * (r * (n - 1)) →
    ¬ (∀ V : Fin N → Fin r → ℤ,
      (∀ i, ∃ j, ¬ ((n : ℤ) ∣ V i j)) →
      ∃ U : Finset (Fin N), U.Nonempty ∧
        (∀ j, (n : ℤ) ∣ ∑ i ∈ U, V i j) ∧
        (∃ j, ¬ ((n : ℤ) ^ 2 ∣ ∑ i ∈ U, V i j)))

/-- Proof: `Paper043.length_limit`. -/
def claim_length_limit : Prop :=
  ∀ {r n p a : ℕ} [Fact (Nat.Prime p)] {ι : Type},
      n = p ^ a → 0 < r → ∀ (b : ι → Fin r → ZMod n) (T : Finset ι),
        (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
        T.card ≤ r * (n - 1)

/-- Proof: `Paper043.all_opposites`. -/
def claim_all_opposites : Prop :=
  ∀ {G : Type} {ι : Type} [AddCommGroup G] [DecidableEq ι] [Fintype ι]
      (p : ℕ) [Fact (Nat.Prime p)] (b : ι → G),
      ∃ T : Finset ι,
        (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 ∧
        ∀ A ⊆ Finset.univ \ T, ∃ B ⊆ T, ∑ i ∈ B, b i = -(∑ i ∈ A, b i)

/-- Proof: `Paper043.opposite_cosets`. -/
def claim_opposite_cosets : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {r n a p : ℕ}
      [Fact (Nat.Prime p)], n = p ^ a → 0 < r →
      ∀ b : ι → Fin r → ZMod n, 2 * (r * (n - 1)) < Fintype.card ι →
        ∃ (i : ι) (T : Finset ι) (x : Fin r → ZMod n), i ∉ T ∧ ∀ h : ℕ,
          (∃ A ⊆ (Finset.univ \ T).erase i, ∑ j ∈ A, b j = x + h • b i) ∧
          (∃ B ⊆ T, ∑ j ∈ B, b j = -(x + h • b i))

/-- Proof: `Paper043.lifting`. -/
def claim_lifting : Prop :=
  ∀ {G : Type} {H : Type} {ι : Type}
      [AddCommGroup G] [AddCommGroup H] [DecidableEq ι] [Fintype ι]
      {n : ℕ} (b : ι → G) (g : ι → H),
      (∃ (i : ι) (T : Finset ι) (x : G), i ∉ T ∧ ∀ h : ℕ,
        (∃ A ⊆ (Finset.univ \ T).erase i, ∑ j ∈ A, b j = x + h • b i) ∧
        (∃ B ⊆ T, ∑ j ∈ B, b j = -(x + h • b i))) →
      (∀ i, n • b i = 0) → (∀ i, n • g i ≠ 0) →
      ∃ U : Finset ι, U.Nonempty ∧ ∑ j ∈ U, b j = 0 ∧ ∑ j ∈ U, g j ≠ 0

/-- Proof: `Paper043.two_maps`. -/
def claim_two_maps : Prop :=
  ∀ {J : Type} [Fintype J] {H : Type} {L : Type}
      [AddCommGroup H] [AddCommGroup L] (p : ℕ), p.Prime →
      ∀ (a : J → ℕ) (N : ℕ) (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
        Function.Surjective A →
        ((∀ x : Fin N → H, (∀ i, A (x i) ≠ 0) →
          ∃ S : Finset (Fin N), S.Nonempty ∧
            A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) ↔
         2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N ∧
         ∀ z : H, p • B z = 0 → A z = 0)

/-- Proof: `Paper043.second_moduli`. -/
def claim_second_moduli : Prop :=
  ∀ {J : Type} [Fintype J] (p : ℕ), p.Prime →
      ∀ (a q : J → ℕ) (N : ℕ), (∀ j, 0 < q j) →
        ((∀ x : Fin N → J → ℤ,
          (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
          ∃ S : Finset (Fin N), S.Nonempty ∧
            (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
            (∃ j, ¬ ((q j : ℤ) ∣ ∑ i ∈ S, x i j))) ↔
         2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N ∧
         ∀ j, 0 < a j → p * p ^ a j ∣ q j)

/-- Proof: `Paper043.mixed_squares`. -/
def claim_mixed_squares : Prop :=
  ∀ {J : Type} [Fintype J] (p : ℕ), p.Prime →
      ∀ (a : J → ℕ) (N : ℕ),
        ((∀ x : Fin N → J → ℤ,
          (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
          ∃ S : Finset (Fin N), S.Nonempty ∧
            (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
            (∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ S, x i j))) ↔
         2 * (∑ j, (p ^ a j - 1)) + 1 ≤ N)

/-- Proof: `Paper043.mixed_least`. -/
def claim_mixed_least : Prop :=
  ∀ {J : Type} [Fintype J] (p : ℕ), p.Prime →
      ∀ a : J → ℕ, IsLeast {N : ℕ | 0 < N ∧ (∀ x : Fin N → J → ℤ,
        (∀ i, ∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ∣ x i j)) →
        ∃ S : Finset (Fin N), S.Nonempty ∧
          (∀ j, ((p ^ a j : ℕ) : ℤ) ∣ ∑ i ∈ S, x i j) ∧
          (∃ j, ¬ (((p ^ a j : ℕ) : ℤ) ^ 2 ∣ ∑ i ∈ S, x i j)))}
        (2 * (∑ j, (p ^ a j - 1)) + 1)

/-- Proof: `Paper043.avoiding_iff`. -/
def claim_avoiding_iff : Prop :=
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
           (∑ i ∈ (Finset.univ \ T).filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1)

/-- Proof: `Paper043.positions`. -/
def claim_positions : Prop :=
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
           (∑ i ∈ (Finset.univ \ T).filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1)

/-- Proof: `Paper043.identity_cancellation`. -/
def claim_identity_cancellation : Prop :=
  ∀ {G : Type} [AddCommGroup G] (p : ℕ) (N : ℕ) (b : Fin N → G) (T : Finset (Fin N)),
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
      (∀ V : Finset (Fin N),
        (∏ i ∈ V, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 →
        V.card ≤ T.card) →
      ∀ U ⊆ Finset.univ \ T,
        (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff (-(∑ i ∈ U, b i)) =
          (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ∧
        ∃ W ⊆ T, (∑ i ∈ W, b i) = -(∑ i ∈ U, b i)

/-- Proof: `Paper043.split_at_maximum`. -/
def claim_split_at_maximum : Prop :=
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
        (∏ i ∈ Finset.univ \ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0

/-- Proof: `Paper043.split_avoiding`. -/
def claim_split_avoiding : Prop :=
  ∀ {J : Type} [Fintype J] {H : Type} {L : Type}
      [AddCommGroup H] [AddCommGroup L] (p : ℕ) [Fact p.Prime] (a : J → ℕ)
      (A : H →+ ((j : J) → ZMod (p ^ a j))) (B : H →+ L),
      (∀ z : H, p • B z = 0 → A z = 0) →
      ∀ {N : ℕ} (x : Fin N → H), (∀ i, A (x i) ≠ 0) →
      (¬ ∃ S : Finset (Fin N), S.Nonempty ∧
        A (∑ i ∈ S, x i) = 0 ∧ B (∑ i ∈ S, x i) ≠ 0) →
      ∃ T : Finset (Fin N), (∏ i ∈ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0 ∧
        (∏ i ∈ Finset.univ \ T, (AddMonoidAlgebra.single (A (x i)) (1 : ZMod p) - 1)) ≠ 0

/-- Proof: `Paper043.one_side`. -/
def claim_one_side : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (p : ℕ), p.Prime →
      ∀ (a : J → ℕ) (N : ℕ) (b : Fin N → (j : J) → ZMod (p ^ a j))
        (v : Fin N → J → ℕ) (T : Finset (Fin N)),
        (∀ i, b i ≠ 0) →
        (∀ i j, ∃ c : ZMod (p ^ a j), b i j = (p ^ v i j) • c) →
        (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
        ∃ f : Fin N → J, ∀ j, (∑ i ∈ T.filter (fun i => f i = j), p ^ v i j) ≤ p ^ a j - 1

/-- Proof: `Paper043.selected_cost`. -/
def claim_selected_cost : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (p : ℕ), p.Prime →
      ∀ (a : J → ℕ) (N : ℕ) (b : Fin N → (j : J) → ZMod (p ^ a j))
        (v : Fin N → J → ℕ) (T : Finset (Fin N)),
        (∀ i ∈ T, ∀ j, ∃ c : ZMod (p ^ a j), b i j = (p ^ v i j) • c) →
        (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
        ∃ f : ↥T → J, ∀ j,
          (∑ i ∈ Finset.univ.filter (fun i : ↥T => f i = j), p ^ v i.val j) ≤ p ^ a j - 1

end RefereeStatement

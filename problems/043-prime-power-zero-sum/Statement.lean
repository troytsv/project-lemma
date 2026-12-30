import Paper043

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

end RefereeStatement

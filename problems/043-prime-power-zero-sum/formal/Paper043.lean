import PPInteger

/-!
The integer statements use the original proof names directly. These four
specializations let the public statement sheet name the auxiliary results.
The check in checks/joint/Levels.lean.in also uses each original theorem at
all of its independent universe levels.
-/

namespace Paper043

theorem length_limit :
  ∀ {r n p a : ℕ} [Fact (Nat.Prime p)] {ι : Type},
    n = p ^ a → 0 < r → ∀ (b : ι → Fin r → ZMod n) (T : Finset ι),
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)) ≠ 0 →
      T.card ≤ r * (n - 1) :=
  @PrimePowerSum.length_of_nonzero.{0}

theorem all_opposites :
  ∀ {G : Type} {ι : Type} [AddCommGroup G] [DecidableEq ι] [Fintype ι]
    (p : ℕ) [Fact (Nat.Prime p)] (b : ι → G),
    ∃ T : Finset ι,
      (∏ i ∈ T, (AddMonoidAlgebra.single (b i) (1 : ZMod p) - 1)).coeff 0 ≠ 0 ∧
      ∀ A ⊆ Finset.univ \ T, ∃ B ⊆ T, ∑ i ∈ B, b i = -(∑ i ∈ A, b i) :=
  @PrimePowerSum.anchor.{0, 0}

theorem opposite_cosets :
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {r n a p : ℕ}
    [Fact (Nat.Prime p)], n = p ^ a → 0 < r →
    ∀ b : ι → Fin r → ZMod n, 2 * (r * (n - 1)) < Fintype.card ι →
      ∃ (i : ι) (T : Finset ι) (x : Fin r → ZMod n), i ∉ T ∧ ∀ h : ℕ,
        (∃ A ⊆ (Finset.univ \ T).erase i, ∑ j ∈ A, b j = x + h • b i) ∧
        (∃ B ⊆ T, ∑ j ∈ B, b j = -(x + h • b i)) :=
  @PrimePowerSum.prime_power_coset.{0}

theorem lifting :
  ∀ {G : Type} {H : Type} {ι : Type}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq ι] [Fintype ι]
    {n : ℕ} (b : ι → G) (g : ι → H),
    (∃ (i : ι) (T : Finset ι) (x : G), i ∉ T ∧ ∀ h : ℕ,
      (∃ A ⊆ (Finset.univ \ T).erase i, ∑ j ∈ A, b j = x + h • b i) ∧
      (∃ B ⊆ T, ∑ j ∈ B, b j = -(x + h • b i))) →
    (∀ i, n • b i = 0) → (∀ i, n • g i ≠ 0) →
    ∃ U : Finset ι, U.Nonempty ∧ ∑ j ∈ U, b j = 0 ∧ ∑ j ∈ U, g j ≠ 0 :=
  @PrimePowerSum.of_opposite.{0, 0, 0}

end Paper043

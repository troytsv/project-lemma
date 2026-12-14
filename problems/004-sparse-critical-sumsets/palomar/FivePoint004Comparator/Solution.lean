module

public import FivePoint004.FiveReflectionTheorem

@[expose] public section

open FivePoint

theorem FivePoint004Comparator.sharp_reflections :
    (∀ (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)), B.card = 5 →
      SparseSpec.progressionFree B →
      (if p = 17 then 16 else 17) ≤ (SparseSpec.reflected B).card) ∧
    (∃ B : Finset (ZMod 17), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 16) ∧
    (∃ B : Finset (ZMod 19), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 17) ∧
    (∃ B : Finset (ZMod 23), B.card = 5 ∧ SparseSpec.progressionFree B ∧
      (SparseSpec.reflected B).card = 17) ∧
    (∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)), B.card = 5 →
      A.card + 2*B.card ≤ p+1 →
      (SparseSpec.restricted A B).card = A.card+B.card-2 →
      (SparseSpec.sums A B).card ≠ p-1) := by
  exact ⟨all_prime_reflection_bound, sharp_at_seventeen, sharp_at_nineteen,
    sharp_at_twenty_three, all_prime_excluded_endpoint⟩

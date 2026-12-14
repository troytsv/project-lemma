module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Basic

@[expose] public section

namespace Mills018Comparator

/-- Maximum order with at most fourteen blocks, each of size at most k. -/
theorem maximum_7 :
  ∀ {k : ℕ}, 7 ≤ k →
    IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i}
      (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)) :=
  by sorry

/-- Minimum number of blocks of size exactly k throughout the stated interval. -/
theorem transition :
  ∀ {k v : ℕ}, 13 ≤ k → 13 * k < 4 * v → 3 * v ≤ 10 * k →
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i}
      (if v ≤ 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0) then 14 else 15) :=
  by sorry

/-- The first order requiring fifteen blocks among all orders at least k. -/
theorem first_fifteen :
  ∀ {k : ℕ}, 13 ≤ k →
    let m := 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0) + 1
    13 * k < 4 * m ∧ 3 * m ≤ 10 * k ∧
      IsLeast {v : ℕ | k ≤ v ∧
        IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
          ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15} m :=
  by sorry

end Mills018Comparator
